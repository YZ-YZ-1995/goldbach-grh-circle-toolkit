/-
Released under the Apache 2.0 license as described in LICENSE.
-/
import GoldbachCircleToolkit.SampledConvolutionSupportKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.SampledConvolution

/-- The support endpoint is 13. Sampling at 1, 5, 9, 13, ... must retain index 3. -/
theorem sampledConvolutionSupportDemo (S : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ)
    (F G : ℝ → ℂ) (hF : ∀ t, F t ≠ 0 → t ≤ 2) (hG : ∀ t, G t ≠ 0 → t ≤ 3) :
    (∑' k : ℕ, value S w F G 2 3 (1 + k * 4)) =
      ∑ k ∈ Finset.range 4, value S w F G 2 3 (1 + k * 4) := by
  rw [tsum_eq_cutoff S w 1 (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)
    (by decide : 0 < (4 : ℕ)) hF hG]
  norm_num

end GoldbachCircleToolkitExamples
