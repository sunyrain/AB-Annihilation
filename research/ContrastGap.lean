import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Algebraic implications of Contrast-Gap.tex. The positive response,
   Gaussian field and numerical enclosures are separate analytic inputs. -/
namespace ContrastGap

theorem half_shift {v h s : ℝ} (hv : s = v/4) :
    h - s + v/4 = h := by linarith

theorem weighted_angle {a c b : ℝ} (ha : a = -b) (hc : c = b/4) :
    c - a/2 = 3*c := by linarith

theorem sharp_heat {x y c f : ℝ} (hc : 3*c ≤ x*y)
    (hf : f = x^2 + y^2 - 2*c) : 8*x^2 ≤ 9*f := by
  linarith only [hc, hf, sq_nonneg (3*y-x)]

theorem sharp_shift {x y c f : ℝ} (hc : 3*c ≤ x*y)
    (hf : f = x^2 + y^2 - 2*c) : 8*y^2 ≤ 9*f := by
  linarith only [hc, hf, sq_nonneg (3*x-y)]

theorem centered_heat {x y c f : ℝ} (hc : 3*c ≤ x*y)
    (hf : f = x^2 + y^2 - 2*c) : (x^2 + y^2 + 2*c)/4 ≤ f/2 := by
  linarith only [hc, hf, sq_nonneg (x-y)]

theorem heat_saturation (x : ℝ) : 9*(x^2+(x/3)^2-2*x*(x/3)/3) = 8*x^2 := by ring

theorem centered_saturation (x : ℝ) :
    (2*x^2+2*x*x/3)/4 = (2*x^2-2*x*x/3)/2 := by ring

theorem feedback_error {x e r : ℝ} (hr : r ≤ 1/100) (hx : 0 ≤ x)
    (h : x ≤ e + 2*r*x) : 49*x ≤ 50*e := by
  linarith only [h, mul_le_mul_of_nonneg_right hr hx]

theorem sign_deficit {u v s r p : ℝ} (h : u-v = r*p) :
    |u|-s*v = (|u|-s*u) + r*s*p := by
  have hs := congrArg (fun y : ℝ => s*y) h
  dsimp only at hs
  linarith only [hs]

theorem moving_crossing {x y e v s t r : ℝ} (hx : t*x = |x|) (hv : v=x+r*y+e) :
    s*v-|x| = r*t*y+(s-t)*(x+r*y)+s*e := by
  rw [hv, ← hx]; ring

theorem crossing_cancellation (l d e : ℝ) :
    (l+e)+(d-e) = l+d := by ring

theorem trace_gain (z y x : ℝ) :
    z*y-z^2/2 = x*y-x^2/2+(z-x)*(y-x)-(z-x)^2/2 := by ring

theorem crossing_square (z y : ℝ) :
    z*(y^2-y*z+z^2/3) = z*(y-z)^2 + z^2*(y-z) + z^3/3 := by ring

theorem clipping_abs {p m : ℝ} (hm : 0 ≤ m) :
    |min m (max 0 p)| ≤ |p| := by
  rw [abs_of_nonneg (le_min hm (le_max_left _ _))]
  exact (min_le_right _ _).trans (max_le (abs_nonneg _) (le_abs_self _))

theorem sign_reflection {u t : ℝ} (ht : 0 ≤ t) :
    (|u+t|+|u-t|)/2 - |u| = max 0 (t-|u|) := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (add_nonneg hu ht)]
    rcases le_total t u with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
      ring
  · rw [abs_of_nonpos hu, abs_of_nonpos (sub_nonpos.mpr (hu.trans ht))]
    rcases le_total t (-u) with h | h
    · rw [abs_of_nonpos (show u+t ≤ 0 by linarith), max_eq_left (sub_nonpos.mpr h)]
      ring
    · rw [abs_of_nonneg (show 0 ≤ u+t by linarith), max_eq_right (sub_nonneg.mpr h)]
      ring

theorem polynomial_majorant {x : ℝ} (hx : 0 ≤ x) :
    (731/1000 + 62/1000*x)^2 + 331/10000 + 154/10000*x
       ≤ (731^2/1000^2 + 331/10000)*(1+x/2+x^2/8) := by
  nlinarith only [hx, sq_nonneg x]

theorem subinterval_shift {z d m v : ℝ} (hz : 0 ≤ z) (hm : z ≤ m)
    (hd : 0 ≤ d) (hv : 0 ≤ v) :
    m*max 0 (z*d-v) ≤ z*max 0 (m*d-v) := by
  rcases le_total (z*d) v with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), mul_zero]
    exact mul_nonneg hz (le_max_left _ _)
  · rw [max_eq_right (sub_nonneg.mpr h)]
    have h' := le_trans h (mul_le_mul_of_nonneg_right hm hd)
    rw [max_eq_right (sub_nonneg.mpr h')]
    linarith only [mul_le_mul_of_nonneg_right hm hv]

theorem prefix_step (k b : ℝ) :
    2*k*b - (2*k+1)*b/3 = (4*k-1)*b/3 := by ring

theorem wallis_sum_first (k b c : ℝ) (h : (2*k+2)*c=(2*k+1)*b) :
    2*k*b+b=2*(k+1)*c := by linarith only [h]

theorem wallis_sum_weighted (k b c : ℝ) (h : (2*k+2)*c=(2*k+1)*b) :
    2*k*(2*k+1)*b/3+(2*k+1)*b=2*(k+1)*(2*(k+1)+1)*c/3 := by
  have hm := congrArg (fun y : ℝ => (2*k+3)*y) h
  dsimp only at hm
  linarith only [hm]

theorem sign_jump (m d f q : ℝ) : q + m*(f+d) = q+m*f+m*d := by ring

theorem odd_even_cancel (x y : ℝ) : (x+y)+(-x+y)=2*y := by ring

theorem endpoint_radius {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1/100) :
    r^2 ≤ 1/10000 := by
  linarith only [mul_nonneg (show 0 ≤ 1/100-r by linarith)
    (show 0 ≤ 1/100+r by linarith)]

theorem root_majorant {x y : ℝ} (h : x^2 ≤ 1+2*y) : x ≤ 1+y := by
  linarith only [h, sq_nonneg (x-1)]

theorem final_gap {r g : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1/100)
    (h : 23942/100000 - 687/10000 - 5/32 - r^2/10
       - 406/100000 - 198/100000 - (374/1000+651/1000-598/1000+263/1000)*r < g) :
    1/1000 < g := by
  linarith only [hs, h, endpoint_radius hr hs]

end ContrastGap
#print axioms ContrastGap.half_shift
#print axioms ContrastGap.weighted_angle
#print axioms ContrastGap.sharp_heat
#print axioms ContrastGap.sharp_shift
#print axioms ContrastGap.centered_heat
#print axioms ContrastGap.heat_saturation
#print axioms ContrastGap.centered_saturation
#print axioms ContrastGap.feedback_error
#print axioms ContrastGap.sign_deficit
#print axioms ContrastGap.moving_crossing
#print axioms ContrastGap.crossing_cancellation
#print axioms ContrastGap.trace_gain
#print axioms ContrastGap.crossing_square
#print axioms ContrastGap.clipping_abs
#print axioms ContrastGap.sign_reflection
#print axioms ContrastGap.polynomial_majorant
#print axioms ContrastGap.subinterval_shift
#print axioms ContrastGap.prefix_step
#print axioms ContrastGap.wallis_sum_first
#print axioms ContrastGap.wallis_sum_weighted
#print axioms ContrastGap.sign_jump
#print axioms ContrastGap.odd_even_cancel
#print axioms ContrastGap.endpoint_radius
#print axioms ContrastGap.root_majorant
#print axioms ContrastGap.final_gap
