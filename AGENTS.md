# Working with the KW scaffold

The [theorem index](llms.txt) gives the fully qualified Lean names, scope and verification record for the two-strand result. Use the [citation metadata](CITATION.cff) when citing this software.

For concept lookup run `python tools/kw.py find "residual stability" --json`. The [interface index](proof/interfaces.json) provides the direct import, source line and paper sections. For a checked downstream consumer start with the [one-strand bend](examples/OneStrandBend.lean) and its [reuse guide](docs/reuse.md).

1. Read the exact goal in [MinimumTarget.lean](lean/MinimumTarget.lean). [KWTwoStrandReference.lean](lean/KWTwoStrandReference.lean) ties that goal to the two named curves, proves one physically moves and exposes the uniqueness ball. For a small geometry-only example start with [KWSeed.lean](lean/KWSeed.lean).
2. Choose the [domain](docs/domain.md), [curvature](docs/curvature.md), or [written](docs/written.md) route. The mathematical route and its substeps are available as JSON in [routes.json](proof/routes.json). A local proof step can be a use of a hypothesis or a few lines in a longer proof.
3. Use `python tools/kw.py module MODULE` to find a module’s source hash, direct imports and immediate consumers. Run `python tools/kw.py headers` with Lean 4.19.0 to compare all the source import lists against the frozen compiled graph.
4. When changing a supplier, follow one named consumer to its statement. Record the actual domains, scalar datum, norms, quantifiers and remaining assumptions. For a new extension add a separate Lean module and build the consumer that needs it.
5. Run the package checks from the [README](README.md). The checksums describe the historical snapshot. Keep a new result and its evidence separately identifiable before updating that snapshot.
