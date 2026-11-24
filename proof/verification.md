# Reading the verification record

## Release checks on November 22, 2026

| Check | Result |
| --- | --- |
| Lean source import headers | The Lean header parser matched the ordered direct imports for all 5,225 project files to their selected objects. |
| Geometry seed | The 17 project dependencies and `KWSeed` compiled from source with the upstream object cache. The default `lake build` also passed in a private checkout with the pinned upstream packages. |
| Both minimum theorems | The exported endpoint sources compiled at trust level zero against the unpacked snapshot in a fresh output directory. Lean accepted the same-datum existential for both and reported `propext`, `Classical.choice` and `Quot.sound` for each. |
| Replay assets | All 35 parts unpacked and all 7,845 non-toolchain object hashes matched. |

These checks ran on Windows with Lean 4.19.0 against the module inventory whose SHA-256 is `4c4f6198fdfe88eed77d64e069766434f56f016c3b9c34340aa5999642b347ed`. To repeat the header comparison, run `python tools/kw.py headers`. The compile commands are in the project README.

## Source and review evidence

The two endpoint import graphs contain 9,106 and 9,116 modules respectively. Shared module names have the same object hash and import list. Their union contains 9,117 modules.

Of the 5,225 project sources in the November 22 snapshot, 5,222 matched a recorded producer source hash for the selected object. Two matched a source recorded alongside a selected Lake build trace. For `SU2Coordinates`, a trust-zero recompilation reproduced the selected object byte for byte. The [source gap list](source-gaps.json) is empty for this snapshot.

The [module index](modules.json) gives each project file’s distributed source hash (`source.sha256`), evidence class and selected object hash. Two [mathlib adaptations](../notices/README.md) carry an updated license and modification notice in their opening comment. For those two files, `source.snapshot_sha256` records the producer source hash. The package verifier restores the original license line in memory and checks that hash as well. The inventory digest in the November 22 record above identifies the inventory before these notices were added.

The optional replay cache preserves one selected object per module outside the Lean toolchain. The unpacker checks every archive and every object. The seed command builds the geometry fixture and its project imports in an empty object directory using only upstream dependencies. The endpoint command recompiles the two endpoint sources, checks their type against the shared existential and reads the transitive axioms from Lean. The [review snapshot](reviews.json) also includes the original proof-walk summaries and receipt digests.

A full bottom-up source build of all research modules on a fresh machine remains a separate milestone. Many historical sources became available through archived producer receipts. Compilation options, the original program’s acceptance of individual suppliers, and the physical interpretation of the theorem each have their own scope. For the intended mathematical application read the route’s review and the definitions of `ValidData`, `ScalarData` and `MinimumKWTarget`.
