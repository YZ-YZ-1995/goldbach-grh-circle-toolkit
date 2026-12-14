/-
The support argument is adapted from a public result by OsmiumD (Apache-2.0).
CGandGameEngineLearner/goldbach-proofs, commit 01a587f472cbc2f23427d0b283857e455194919f.
Released under the Apache 2.0 license as described in LICENSE.
-/
import Mathlib

/-!
# Exact truncation for a weighted convolution along an arithmetic progression

Two windows may have different scales and different upper bounds on their supports.
The summation set and coefficient can depend on the output index. Only the upper
support bounds enter the cutoff. In particular the windows need no smoothness.
-/

namespace GoldbachCircleToolkit.SampledConvolution

/-- A weighted convolution with a reflected second window. The natural subtraction
also allows indexing sets extending past the output index. -/
noncomputable def value (S : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ)
    (F G : ℝ → ℂ) (X Y : ℝ) (h : ℕ) : ℂ :=
  ∑ m ∈ S h, w h m * F (m / X) * star (G (((h - m : ℕ) : ℝ) / Y))

variable {S : ℕ → Finset ℕ} {w : ℕ → ℕ → ℂ} {F G : ℝ → ℂ}
variable {X Y B C : ℝ} {a d k : ℕ}

/-- Every nonzero output lies below the sum of the two scaled endpoints. -/
theorem output_le (hX : 0 < X) (hY : 0 < Y)
    (hF : ∀ t, F t ≠ 0 → t ≤ B) (hG : ∀ t, G t ≠ 0 → t ≤ C)
    {h : ℕ} (hne : value S w F G X Y h ≠ 0) :
    (h : ℝ) ≤ B * X + C * Y := by
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hf : F (m / X) ≠ 0 := fun e => hm (by rw [e, mul_zero, zero_mul])
  have hg : G (((h - m : ℕ) : ℝ) / Y) ≠ 0 := fun e => hm (by rw [e, star_zero, mul_zero])
  have hnat : h ≤ m + (h - m) := by omega
  calc
    (h : ℝ) ≤ (m : ℝ) + ((h - m : ℕ) : ℝ) := by exact_mod_cast hnat
    _ ≤ B * X + C * Y :=
      add_le_add ((div_le_iff₀ hX).mp (hF _ hf)) ((div_le_iff₀ hY).mp (hG _ hg))

/-- Explicit last possible nonzero sample on the progression with offset a and step d. -/
theorem index_le (hX : 0 < X) (hY : 0 < Y) (hd : 0 < d)
    (hF : ∀ t, F t ≠ 0 → t ≤ B) (hG : ∀ t, G t ≠ 0 → t ≤ C)
    (hne : value S w F G X Y (a + k * d) ≠ 0) :
    k ≤ ⌊(B * X + C * Y - a) / d⌋₊ := by
  have h := output_le hX hY hF hG hne
  rw [Nat.cast_add, Nat.cast_mul] at h
  apply Nat.le_floor
  exact (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
    (le_sub_iff_add_le'.mpr h)

/-- Replace the infinite sum by an explicit finite sum, including the boundary sample. -/
theorem tsum_eq_cutoff (S : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ) (a : ℕ)
    (hX : 0 < X) (hY : 0 < Y) (hd : 0 < d)
    (hF : ∀ t, F t ≠ 0 → t ≤ B) (hG : ∀ t, G t ≠ 0 → t ≤ C) :
    (∑' k : ℕ, value S w F G X Y (a + k * d)) =
      ∑ k ∈ Finset.range (⌊(B * X + C * Y - a) / d⌋₊ + 1),
        value S w F G X Y (a + k * d) := by
  refine tsum_eq_sum fun k hk => ?_
  by_contra h
  exact hk (Finset.mem_range.mpr (Nat.lt_succ_of_le (index_le hX hY hd hF hG h)))

/-- Compact windows supply the endpoint bounds automatically. -/
theorem finite_support (S : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ) (a : ℕ)
    (hX : 0 < X) (hY : 0 < Y) (hd : 0 < d)
    (hF : HasCompactSupport F) (hG : HasCompactSupport G) :
    (Function.support fun k : ℕ => value S w F G X Y (a + k * d)).Finite := by
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport F) from hF).bddAbove
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport G) from hG).bddAbove
  apply (Set.finite_Iic ⌊(B * X + C * Y - a) / d⌋₊).subset
  intro k hk
  exact index_le hX hY hd (fun _ ht => hB (subset_tsupport F ht))
    (fun _ ht => hC (subset_tsupport G ht)) hk

end GoldbachCircleToolkit.SampledConvolution
