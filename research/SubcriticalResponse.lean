import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Scalar implications of Subcritical-Response.tex. The kernel estimates,
   the field limit and Brownian motion arguments require analytic review. -/
namespace SubcriticalResponse

theorem early_cost (d a invp : ℝ) :
    (2-d)/4 + ((1+d/2)/2-a) - d*invp/2 = 1-a-d*invp/2 := by ring

theorem three_dimensions {invp : ℝ} (h : invp < 1/6) :
    0 < (2-3)/4 + ((1+3/2)/2-3/4) - 3*invp/2 := by linarith

theorem spatial_cost (v x y : ℝ) (hv : 0 ≤ v) :
    v*x^2 ≤ 2*v*(x-y)^2+2*v*y^2 := by
  nlinarith only [mul_nonneg hv (sq_nonneg (x-2*y))]

theorem marginal_low {mass small level : ℝ} (hl : 0 < level)
    (hu : mass < level) (hb : 2*level*(1-small) ≤ mass) : 1/2 < small := by
  by_contra h
  linarith only [hu, hb, mul_nonneg hl.le (sub_nonneg.mpr (le_of_not_gt h))]

theorem weak_low {mass volume err level : ℝ} (hl : 0 < level)
    (hu : mass ≤ level*volume) (hb : 2*level*(volume-err) ≤ mass) :
    volume ≤ 2*err := by
  by_contra h
  linarith only [hu, hb, mul_pos hl (sub_pos.mpr (lt_of_not_ge h))]

theorem shift_small {u h p : ℝ} (hu : u ≤ h) (hh : 0 ≤ h) (hp : p ≤ 1) :
    u+h*p ≤ 2*h := by linarith only [hu, mul_le_mul_of_nonneg_left hp hh]

theorem shift_large {u h p : ℝ} (hu : u ≤ h) (hh : 0 ≤ h) (hp : 1 ≤ p) :
    u+h ≤ min (u+h*p) (2*h) := by
  apply le_min
  · linarith only [mul_le_mul_of_nonneg_left hp hh]
  · linarith only [hu]

theorem kept_sign {u v h : ℝ} (hu : h < |u|) (hv : |u-v| ≤ h) :
    (0 < u ∧ 0 < v) ∨ (u < 0 ∧ v < 0) := by
  have ht := abs_nonneg (u-v)
  rcases le_total 0 u with hp | hp
  · rw [abs_of_nonneg hp] at hu
    left
    constructor <;> linarith only [hu, ht, hv, le_abs_self (u-v)]
  · rw [abs_of_nonpos hp] at hu
    right
    constructor <;> linarith only [hu, ht, hv, neg_le_abs (u-v)]

theorem quotient_error (a b y x r s : ℝ) :
    (a*x+y+r) - (b*x+y+s) = (a-b)*x + (r-s) := by ring

theorem signed_gain {v c z l err : ℝ}
    (hc : err < c) (hz : 0 < z) (hl : 0 < l) (hv : z*l*(c-err) ≤ v) :
    0 < v := lt_of_lt_of_le (mul_pos (mul_pos hz hl) (sub_pos.mpr hc)) hv

theorem weighted_slope {u v a b c d : ℝ}
    (h : a*u+b*v = -c*d) (he : u = v) : (a+b)*u = -c*d := by
  rw [he, add_mul, ← h, he]

theorem field_quadratic (c w h r t : ℝ) :
    (c+(r+t)*w+(r+t)^2*h) - (c+r*w+r^2*h) - t*(w+2*r*h) = t^2*h := by ring

theorem field_tangent (w h r a b : ℝ) :
    w+r*(h+a)+r*(h+b) = w+2*r*h+r*(a+b) := by ring

theorem signed_secants {s c t err : ℝ} (ht : 0 < t)
    (hf : t*s ≤ t*c+t*err) (hb : (-t)*s ≤ (-t)*c+t*err) :
    |s-c| ≤ err := by
  apply abs_le.mpr
  constructor
  · by_contra h
    linarith only [hb, mul_pos ht (sub_pos.mpr (lt_of_not_ge h))]
  · by_contra h
    linarith only [hf, mul_pos ht (sub_pos.mpr (lt_of_not_ge h))]

theorem excess_slope {k : ℝ} (h : 1712/10000 < k) :
    299/10000 < 2*k - 5/16 := by linarith

theorem end_rounding {tau t l z : ℝ} (ha : 0 ≤ tau) (hb : tau ≤ t)
    (hc : t ≤ tau+z) (ht : t ≤ 1) (hl : 0 ≤ l) :
    tau ≤ t+l*(1-t) ∧ t+l*(1-t) ≤ tau+z+l := by
  constructor
  · linarith only [hb, mul_nonneg hl (sub_nonneg.mpr ht)]
  · linarith only [hc, mul_nonneg hl (ha.trans hb)]

theorem clock_fast {e a b f : ℝ} (he : 0 ≤ e) (hs : e < a-b)
    (hl : b ≤ f) (hu : f ≤ a) :
    0 ≤ e+a-f ∧ e+a-f ≤ 2*(a-b) := by constructor <;> linarith

theorem clock_slow {e a b f : ℝ} (he : a-b ≤ e) (hs : e ≤ 2*(a-b))
    (hl : b ≤ f) (hu : f ≤ a) :
    0 ≤ e+b-f ∧ e+b-f ≤ 2*(a-b) := by constructor <;> linarith

theorem endpoint_test {c m n x y : ℝ} (hc : 0 < c)
    (hx : 4*c*x=m) (hy : c*y=n) : y < x ↔ 4*n < m := by
  rw [← hx, ← hy]
  constructor
  · intro h
    linarith only [mul_pos hc (sub_pos.mpr h)]
  · intro h
    by_contra h'
    linarith only [h, mul_nonneg hc.le (sub_nonneg.mpr (le_of_not_gt h'))]

end SubcriticalResponse
#print axioms SubcriticalResponse.early_cost
#print axioms SubcriticalResponse.three_dimensions
#print axioms SubcriticalResponse.spatial_cost
#print axioms SubcriticalResponse.marginal_low
#print axioms SubcriticalResponse.weak_low
#print axioms SubcriticalResponse.shift_small
#print axioms SubcriticalResponse.shift_large
#print axioms SubcriticalResponse.kept_sign
#print axioms SubcriticalResponse.quotient_error
#print axioms SubcriticalResponse.signed_gain
#print axioms SubcriticalResponse.weighted_slope
#print axioms SubcriticalResponse.field_quadratic
#print axioms SubcriticalResponse.field_tangent
#print axioms SubcriticalResponse.signed_secants
#print axioms SubcriticalResponse.excess_slope
#print axioms SubcriticalResponse.end_rounding
#print axioms SubcriticalResponse.clock_fast
#print axioms SubcriticalResponse.clock_slow
#print axioms SubcriticalResponse.endpoint_test
