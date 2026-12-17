import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Final implications for the comparison theorem
The scalar estimates come from Section 11 and the appendix.
-/
namespace AB.Rem

/-- Combine the three error bounds in Section 11. -/
theorem combine (t μ err : ℝ) (ht : 0 ≤ t) (hμ : 0.79 ≤ μ)
    (h : μ*|err| ≤ 1000*t^5 + 10000*t^5 + 500000*t^5) :
    |err| ≤ 10^6*t^5 := by
  have ha := mul_le_mul_of_nonneg_right hμ (abs_nonneg err)
  linarith only [h, ha, (by positivity : 0 ≤ t^5)]

/-- An arbitrary sign test supports the absolute value at the final charge.
    Here s is the old sign, v the test and x the final charge. -/
theorem support (s v x : ℝ) (hv : |v| ≤ 1) : (v-s)*x ≤ |x|-s*x := by
  have h : v*x ≤ |x| := calc
    _ ≤ |v*x| := le_abs_self _
    _ = |v| * |x| := abs_mul _ _
    _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hv (abs_nonneg _)
    _ = _ := one_mul _
  linarith only [h]

/-- Bounds on the two response norms with the sharper bound for Y. -/
theorem response (r d e : ℝ) (hr : 0 < r) (hr' : r ≤ 1/1000)
    (hd : 0 ≤ d) (hd' : d ≤ 0.577*r + Real.sqrt 2*r*d)
    (he : e ≤ Real.sqrt 2*r*d) : d < 0.58*r ∧ e < 0.83*r^2 := by
  have rt : Real.sqrt 2 ≤ 1.415 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcap := mul_le_mul_of_nonneg_right rt (mul_nonneg hr.le hd)
  have dcap : d < 0.58*r := by
    linarith only [hd', hcap, mul_le_mul_of_nonneg_right hr' hd, hr]
  exact ⟨dcap, by linarith only [he, hcap, mul_lt_mul_of_pos_left dcap hr, sq_pos_of_pos hr]⟩

/-- The two leakage terms from the degree split of the sign test. -/
theorem degree_error (r t μ cost : ℝ) (ht : 0 ≤ t)
    (hm : 0.79788 ≤ μ)
    (hc : μ*cost ≤ Real.sqrt 2 * (502*r^2*0.58+0.745*t*0.038)) :
    cost ≤ 520*r^2+0.051*t := by
  have rt : Real.sqrt 2 ≤ 1.415 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  apply le_of_mul_le_mul_left _ (show 0 < μ by linarith)
  linarith only [hc, ht, sq_nonneg r,
    mul_le_mul_of_nonneg_right rt (by positivity : 0 ≤ 502*r^2*0.58+0.745*t*0.038),
    mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 520*r^2+0.051*t)]

/-- In (55) divide by μr². G and m are the sign-test and mixed terms
    before multiplication by 1−30r. The last two terms are e and l. -/
theorem tilted (r t x B G m e l : ℝ) (hr : 0 < r) (hr' : r ≤ 1/1000)
    (ht : 0 ≤ t) (hb : -0.0687 < B)
    (hg : 0.2399 - 2.54*r - 0.000133 - 0.5*r^2 ≤ G)
    (hm : -(520*r^2+0.051*t) ≤ m)
    (he : -0.5*r ≤ e) (hl : -0.000076 ≤ l)
    (hx : B + (1-30*r)*(G+m) + e + l ≤ (x-1)/r^2) :
    0.0147 - 10.8*r - 0.051*t + 5/32 + 5*r^2 < (x-1)/r^2 := by
  have hw : 0 ≤ 1-30*r := by linarith
  have hw' : 1-30*r ≤ 1 := by linarith
  have h₀ := mul_le_mul_of_nonneg_left (add_le_add hg hm) hw
  have h₁ := mul_le_mul_of_nonneg_right hw'
    (show 0 ≤ 2.54*r+0.000133+0.5*r^2+520*r^2+0.051*t by positivity)
  linarith only [h₀, h₁, hx, he, hl, hb, hr, mul_le_mul_of_nonneg_right hr' hr.le]

/-- Equation (56), with r the absolute contrast. -/
theorem small_contrast (r x y : ℝ) (hr : 0 < r) (hr' : r ≤ 1/1000)
    (hx : 0.0147 - 10.8*r - 0.051*Real.sqrt r + 5/32 + 5*r^2 < (x-1)/r^2)
    (hy : y^2 ≤ 1 + 5*r^2/16 + 8*r^4/(1-r^2)) :
    1/500 < 0.0147 - 10.8*r - 0.051*Real.sqrt r ∧
    0.0147 - 10.8*r - 0.051*Real.sqrt r < (x-y)/r^2 ∧ r^2/500 < x-y := by
  have hp := sq_pos_of_pos hr
  have hu : r^2 ≤ 1/1000000 := by nlinarith
  have hs : Real.sqrt r ≤ 0.0317 := by
    nlinarith only [Real.sq_sqrt hr.le, hr', Real.sqrt_nonneg r]
  have hc : 8*r^4/(1-r^2) ≤ 10*r^4 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-r^2)).2
    rw [mul_comm 8, mul_comm 10, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hu]) (by positivity)
  have upper : (y-1)/r^2 ≤ 5/32+5*r^2 := by
    apply (div_le_iff₀ hp).2
    linarith only [sq_nonneg (y-1), hy, hc]
  have margin : 1/500 < 0.0147 - 10.8*r - 0.051*Real.sqrt r := by linarith only [hr', hs]
  have gap : 0.0147 - 10.8*r - 0.051*Real.sqrt r < (x-y)/r^2 := by
    rw [show x-y = (x-1)-(y-1) by ring, sub_div]
    linarith only [hx, upper]
  refine ⟨margin, gap, ?_⟩
  linarith only [(lt_div_iff₀ hp).mp (margin.trans gap)]

#print axioms combine
#print axioms support
#print axioms response
#print axioms degree_error
#print axioms tilted
#print axioms small_contrast
end AB.Rem
