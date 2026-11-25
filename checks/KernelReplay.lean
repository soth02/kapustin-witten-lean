import Lean.Replay
import Lean.Util.ForEachExpr
import Lean.Util.Path

open Lean

namespace KWKernelReplay

private def roots := [
  `KWExistentialSource.exists_valid_scalar_minimum_kw_target,
  `KWReferenceCurvature.exists_valid_scalar_minimum_kw_target,
  `KWReferenceCurvature.reference_with_error]

private def permitted := [``propext, ``Classical.choice, ``Quot.sound]

structure Context where
  source : Kernel.Environment
  core : Kernel.Environment

structure State where
  checked : Kernel.Environment
  visited : NameHashSet := {}
  added : Nat := 0
  axioms : NameSet := {}

abbrev M := ReaderT Context (StateRefT State IO)

private def report (line : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn line
  out.flush

/-- Include projection structure names and literal types, which foldConsts skips. -/
private def dependencies (e : Expr) : IO NameSet := do
  let (_, deps) ← (e.forEach fun node => do
    match node with
    | .const n _ | .proj n _ _ => modify (·.insert n)
    | .lit (.natVal _) => modify (·.insert ``Nat)
    | .lit (.strVal _) => modify (·.insert ``String)
    | _ => pure () : StateRefT NameSet IO Unit).run {}
  return deps

private def fetch (n : Name) : M ConstantInfo := do
  let some ci := (← read).source.find? n | throw <| IO.userError s!"Missing declaration {n}"
  if ci.name != n || ci.isUnsafe || ci.isPartial then
    throw <| IO.userError s!"Invalid, unsafe or partial declaration {n}"
  return ci

private def add (n : Name) (d : Declaration) : M Unit := do
  match (← get).checked.addDeclCore 0 d none with
  | .error e => throw <| IO.userError s!"Kernel rejected {n}: {← (e.toMessageData {}).toString}"
  | .ok env =>
    modify fun s => { s with checked := env, added := s.added + 1 }
    if (← get).added % 10000 == 0 then report s!"Replayed {(← get).added} declarations"

private def checkAxiom (a : AxiomVal) : M Unit := do
  let some (.axiomInfo trusted) := (← read).core.find? a.name
    | throw <| IO.userError s!"Nonstandard axiom {a.name}"
  unless permitted.contains a.name && a.levelParams == trusted.levelParams && a.type == trusted.type do
    throw <| IO.userError s!"Unexpected axiom or axiom signature {a.name}"
  modify fun s => { s with axioms := s.axioms.insert a.name }

private def compareGenerated (expected : ConstantInfo) : M Unit := do
  let some actual := (← get).checked.find? expected.name
    | throw <| IO.userError s!"Missing kernel-generated declaration {expected.name}"
  let same := match expected, actual with
    | .inductInfo a, .inductInfo b =>
      a.type == b.type && a.levelParams == b.levelParams && a.numParams == b.numParams &&
      a.numIndices == b.numIndices && a.all == b.all && a.ctors == b.ctors &&
      a.numNested == b.numNested && a.isRec == b.isRec && a.isUnsafe == b.isUnsafe &&
      a.isReflexive == b.isReflexive
    | .ctorInfo a, .ctorInfo b => a == b
    | .recInfo a, .recInfo b => a == b
    | .quotInfo a, .quotInfo b =>
      a.type == b.type && a.levelParams == b.levelParams && (match a.kind, b.kind with
        | .type, .type | .ctor, .ctor | .ind, .ind | .lift, .lift => true
        | _, _ => false)
    | _, _ => false
  unless same do throw <| IO.userError s!"Kernel-generated declaration differs at {expected.name}"

/-- Inductives are submitted with their entire mutual block. Their generated constructors and
    recursors are compared with the input. Quotient primitives are generated in a single step. -/
private partial def replay (n : Name) : M Unit := do
  if (← get).visited.contains n then return
  let ci ← fetch n
  modify fun s => { s with visited := s.visited.insert n }
  match ci with
  | .inductInfo i =>
    if ((← get).checked.find? n).isSome then
      compareGenerated ci
      return
    unless i.all.contains n do throw <| IO.userError s!"Inductive missing from its block: {n}"
    for member in i.all do
      modify fun s => { s with visited := s.visited.insert member }
    let mut types := []
    for member in i.all do
      let .inductInfo m ← fetch member
        | throw <| IO.userError s!"Missing mutual inductive {member}"
      if m.isUnsafe || m.all != i.all then throw <| IO.userError s!"Invalid mutual inductive {member}"
      for dep in ← dependencies m.type do replay dep
      let mut ctors := []
      for cn in m.ctors do
        let .ctorInfo c ← fetch cn | throw <| IO.userError s!"Expected constructor {cn}"
        for dep in ← dependencies c.type do
          unless i.all.contains dep do replay dep
        ctors := { name := cn, type := c.type } :: ctors
      types := { name := member, type := m.type, ctors := ctors.reverse } :: types
    add n (.inductDecl i.levelParams i.numParams types.reverse false)
    for member in i.all do
      let .inductInfo m ← fetch member | throw <| IO.userError s!"Missing mutual inductive {member}"
      compareGenerated (.inductInfo m)
      for cn in m.ctors do
        compareGenerated (← fetch cn)
        modify fun s => { s with visited := s.visited.insert cn }
  | .ctorInfo c =>
    replay c.induct
    compareGenerated ci
  | .recInfo r =>
    for member in r.all do replay member
    compareGenerated ci
    for dep in ← dependencies r.type do replay dep
    for rule in r.rules do
      replay rule.ctor
      for dep in ← dependencies rule.rhs do replay dep
  | .quotInfo _ =>
    if ((← get).checked.find? ``Quot).isNone then
      replay ``Eq
      add ``Quot .quotDecl
    compareGenerated ci
  | _ =>
    for dep in ← dependencies ci.type do replay dep
    if let some body := ci.value? (allowOpaque := true) then
      for dep in ← dependencies body do replay dep
    match ci with
    | .axiomInfo a => checkAxiom a; add n (.axiomDecl a)
    | .defnInfo d => add n (.defnDecl d)
    | .thmInfo t => add n (.thmDecl t)
    | .opaqueInfo o => add n (.opaqueDecl o)
    | _ => throw <| IO.userError s!"Unexpected declaration kind {n}"

/-- Validate an actual supplier's proof under a fresh name, then replace only the proof body. -/
private def proofControl (source checked : Kernel.Environment) : IO Unit := do
  let supplier := `KWReferenceCurvature.scalar_data
  let some (.thmInfo t) := source.find? supplier | throw <| IO.userError s!"Missing control {supplier}"
  unless (checked.find? supplier).isSome do throw <| IO.userError s!"Unreplayed control {supplier}"
  let probe := { t with name := `KWKernelReplay.control }
  if let .error e := checked.addDeclCore 0 (.thmDecl probe) none then
    throw <| IO.userError s!"Valid supplier control rejected: {← (e.toMessageData {}).toString}"
  match checked.addDeclCore 0 (.thmDecl { probe with value := mkConst ``True.intro }) none with
  | .error (.declTypeMismatch ..) => IO.println s!"Proof control: valid {supplier} accepted, replacement True.intro rejected by kernel type mismatch"
  | .error e => throw <| IO.userError s!"Wrong control failure: {← (e.toMessageData {}).toString}"
  | .ok _ => throw <| IO.userError "Kernel accepted the replacement proof"

def run : IO Unit := do
  let start ← IO.monoMsNow
  let systemPath ← getBuiltinSearchPath (← getBuildDir)
  searchPathRef.set systemPath
  let core ← importModules #[{ module := `Init.Core }] {} 0
  searchPathRef.set (systemPath ++ (← addSearchPathFromEnv []))
  let source ← importModules #[{ module := `KWExistentialMinimum }, { module := `KWReferenceCurvatureGoal }] {} 0
  let empty ← mkEmptyEnvironment 0
  let (_, s) ← (do
    for n in roots do
      let .thmInfo _ ← fetch n | throw <| IO.userError s!"Root {n} is not a theorem"
      replay n
      unless ((← get).checked.find? n).isSome do throw <| IO.userError s!"Missing replayed root {n}"
      report s!"Replayed root {n}, cumulative names {(← get).visited.size}"
    : M Unit).run { source := source.toKernelEnv, core := core.toKernelEnv } |>.run { checked := empty.toKernelEnv }
  unless s.axioms.toList.length == permitted.length && permitted.all s.axioms.contains do
    throw <| IO.userError s!"Unexpected final axiom set {s.axioms.toList}"
  proofControl source.toKernelEnv s.checked
  IO.println s!"KERNEL_REPLAY_OK roots={roots.length} names={s.visited.size} kernel_additions={s.added} axioms={s.axioms.toList} elapsed_ms={(← IO.monoMsNow) - start}"

end KWKernelReplay

def main : IO Unit := KWKernelReplay.run

