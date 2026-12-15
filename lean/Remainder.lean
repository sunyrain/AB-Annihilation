import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Final implications for the comparison theorem
Here t = sqrt |r|. The probabilistic estimates are external hypotheses.
-/
namespace AB.Rem

/-- Combine the three error bounds in Section 7. -/
theorem combine (t μ err : ℝ) (ht : 0 ≤ t) (hμ : 0.79 ≤ μ)
    (h : μ*|err| ≤ 1000*t^5 + 10000*t^5 + 500000*t^5) :
    |err| ≤ 10^6*t^5 := by
  have ha := mul_le_mul_of_nonneg_right hμ (abs_nonneg err)
  linarith only [h, ha, (by positivity : 0 ≤ t^5)]

/-- Final bound as printed in Theorem 6, with the binomial estimate
    supplied directly on the square of the comparison amplitude. -/
theorem small_contrast (r x y κ : ℝ) (hr : 0 < |r|) (hr' : |r| ≤ 1/10^18)
    (hk : 0.1595 < κ)
    (hx : |x - 1 - κ*r^2| ≤ 10^6*r^2*Real.sqrt |r|)
    (hy : y^2 ≤ 1 + 5*r^2/16 + 8*r^4/(1-r^2)) :
    r^2/500 < x-y := by
  have h₀ : 0 < r^2 := sq_pos_of_ne_zero (abs_pos.mp hr)
  have hu : r^2 ≤ 1/10^36 := by
    have ht := mul_le_mul hr' hr' hr.le (by norm_num)
    rw [← sq, sq_abs] at ht
    linarith only [ht]
  have hs : Real.sqrt |r| ≤ 1/10^9 := by
    nlinarith only [Real.sq_sqrt hr.le, hr', Real.sqrt_nonneg |r|]
  have hc : 8*r^4/(1-r^2) ≤ 10*r^4 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-r^2)).2
    rw [mul_comm 8, mul_comm 10, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hu]) (by positivity)
  have upper : y ≤ 1+5*r^2/32+5*r^4 := by
    linarith only [sq_nonneg (y-1), hy, hc]
  have lower := (abs_le.mp hx).1
  linarith only [mul_lt_mul_of_pos_right hk h₀, upper, lower, h₀,
    mul_le_mul_of_nonneg_right hu h₀.le,
    mul_le_mul_of_nonneg_left hs h₀.le]

#print axioms combine
#print axioms small_contrast
end AB.Rem
