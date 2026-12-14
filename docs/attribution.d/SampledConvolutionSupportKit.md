# SampledConvolutionSupportKit

Contributed by YZ-YZ-1995 under Apache-2.0. The proof that a nonzero summand bounds both coordinates is adapted from [OsmiumD’s public proof](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/01a587f472cbc2f23427d0b283857e455194919f) in the Apache-2.0 project CGandGameEngineLearner/goldbach-proofs. That source was verified directly in CI and carries no separate file-level copyright notice.

The [module](../../lean/GoldbachCircleToolkit/SampledConvolutionSupportKit.lean) allows two independent windows, scales and upper endpoints, arbitrary summation sets and coefficients, and a shifted arithmetic progression. The explicit index bound yields a finite sum with the endpoint included. The [example](../../lean/Examples/SampledConvolutionSupportKitDemo.lean) checks a sample at the support boundary.

GPT-6 with Codex 0.172.0-alpha.2 assisted the formalization. The module uses only Mathlib and introduces no axioms.
