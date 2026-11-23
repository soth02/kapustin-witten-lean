import Lean.Elab.ParseImportsFast

/-- Read direct imports with the header parser used by Lake. -/
def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "expected the Lean source directory")
  for entry in ← (System.FilePath.mk directory).readDir do
    if entry.path.extension == some "lean" then
      let name := entry.path.fileStem.get!
      let source ← IO.FS.readFile entry.path
      let imports ← Lean.parseImports' source entry.path.toString
      IO.println (name ++ "\t" ++ String.intercalate " " (imports.toList.map fun i => i.module.toString))
