# Upstream notices

The license text from each dependency checkout named by the Lake manifest is included in this directory. Those upstream notices apply to their respective packages. The Lean toolchain is installed separately.

## Modified mathlib sources

The following files include code from the pinned mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Both carry their original copyright and author notices and use the [mathlib Apache 2.0 license](mathlib-LICENSE).

| KW file | Changes made for KW | Pinned upstream source |
| --- | --- | --- |
| [Norm517.lean](../lean/Norm517.lean) | Uses the `KWSmooth517` namespace, changes the imports and retains a subset of the normalized bump-function API. | [Normed.lean](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/Calculus/BumpFunction/Normed.lean) |
| [Input3MathlibAddCircleMulti.lean](../lean/Input3MathlibAddCircleMulti.lean) | Removes the local `L²` notation and writes the `Lp` space explicitly in Fourier-basis and series statements and their documentation. | [AddCircleMulti.lean](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/Fourier/AddCircleMulti.lean) |

## KW project code

The original KW project code is available under the [MIT License](../LICENSE). The upstream packages and the two adapted mathlib files retain the licenses identified above.
