# KW proof statistics

Release **v0.1.1** · commit `aabd3d2cf3aecb955798c1300217fb9755325789` · Lean 4.19.0. The two-strand project contains **92,396 distinct source-declared theorem and lemma names** across its library and worked example. **92,324** have proofs whose full dependency chains use at most Lean’s three standard axioms. All seven audited public results are in this group. [Machine-readable statistics](../proof/metrics.json)

## Source size

| Tagged Lean source | Files | Physical lines | Code-bearing lines | `theorem` commands | `lemma` commands |
| --- | ---: | ---: | ---: | ---: | ---: |
| Project library | 5,227 | 870,840 | 759,122 | 92,173 | 224 |
| Worked example | 1 | 32 | 21 | 1 | 0 |
| Verification commands | 3 | 205 | 176 | 0 | 0 |
| Archived proof evidence | 6 | 202 | 184 | 3 | 0 |
| **All tracked Lean files** | 5,237 | 871,279 | 759,503 | 92,177 | 224 |

The total includes 30,948 comment-only lines and 80,828 blank lines. Lines containing both code and comments count as code. The library also has 10,836 explicit `def` commands, 460 abbreviations and 49 structures. A single source line can contain several proof steps.

The library and example contribute 92,398 theorem and lemma declarations by source occurrence. Two fully qualified names each occur in two modules, giving 92,396 distinct names. For each name, the stored theorem types and bodies agreed with the active environment. Lean also generates theorems for definitions and other constructs. Including generated theorems gives 140,487 distinct compiled theorem names. [Duplicates and declaration counts](../proof/metrics.json)

## Proofs and admissions

| Distinct source-declared theorem and lemma names in the library and example | Count |
| --- | ---: |
| Use at most `propext`, `Classical.choice` and `Quot.sound` | 92,324 |
| ↳ Of these, use zero axioms under Lean’s axiom collector | 1,584 |
| Reference the admission axiom `sorryAx` directly | 54 |
| Depend on an admission through another declaration | 18 |

The 54 direct admissions occur in four historical modules. The JSON lists all 72 affected names with their file, line and dependency classification. The named theorems in this census reach no other axioms. The seven public results each reach exactly the three standard axioms. [Admission inventory](../proof/metrics.json) · [Public axiom checks](../proof/validation.json)

## How much of the library enters the minimum proof?

| Proof dependency walk | Distinct source-declared project theorem and lemma names |
| --- | ---: |
| Direct minimum | 76,448 |
| Curvature minimum | 76,373 |
| Shared by both | 76,348 |
| Direct route only | 100 |
| Curvature route only | 25 |

Each walk starts at its endpoint and follows compiled proof dependencies through helper definitions, generated declarations and upstream libraries. The table counts each source-declared project theorem or lemma reached, including the endpoint. It measures reuse of formal statements. Distinct names can state the same mathematics. [Direct endpoint](../lean/KWExistentialMinimum.lean) · [Curvature endpoint](../lean/KWReferenceCurvatureGoal.lean)

## Imports and verification

The only tracked file with zero explicit imports, `B557Fun.lean`, contains one named theorem, `B557.omOK_true`, and uses Lean’s implicit prelude. A broader set of 182 modules, containing 193 distinct source-declared theorem or lemma names, has only project and Lean toolchain modules in its combined import closure. The minimum proof uses mathlib and other upstream libraries. A downstream user can access the named reference theorems with one direct import, `import KWTwoStrandReference`. [Prelude-only source file](../lean/B557Fun.lean) · [Worked import example](../examples/OneStrandBend.lean)

The tagged verification record reports that all 5,225 historical project modules were rebuilt from source, with zero failures, using 2,620 pinned upstream objects. Across the two historical endpoint import graphs, the inventory also records 1,272 toolchain modules. A separate trust-level-zero kernel replay of the two minimum proofs and the residual-error theorem visited 174,977 distinct names and accepted 173,713 kernel submissions. [Verification record](../proof/verification.md)

## Counting method

The source census read the Git blobs at the displayed commit. Every theorem and lemma occurrence in the library and worked example matched a stored Lean theorem by module, identifier and declaration line. The compiled census used the frozen historical project objects and freshly elaborated the seed, public reference module and example. Checks and archived evidence contribute to source-size totals only.

The dependency census followed the rules of Lean 4.19’s axiom collector. A separate native Lean pass checked the union of axioms across all 92,324 qualifying names, checked the 1,584 axiom-free names together, and confirmed the presence of `sorryAx` for each of the other 72 names individually. [Machine-readable methods and results](../proof/metrics.json)

The source library and example contain zero explicit `axiom` or `constant` commands. Compiled project module tables contain 140 axiom-kind entries with compiler-internal names. The compiled theorem dependency walks reach none of those entries.
