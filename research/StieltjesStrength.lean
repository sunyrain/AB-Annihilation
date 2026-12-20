import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Selected algebraic steps of Stieltjes-Strength.tex. Positive measures,
   heat equations, Gaussian expectations and quadrature require paper proofs. -/
namespace StieltjesStrength

theorem change_variables (x z g : ℝ) :
    (1+x)-(1+x)^2+z*g^2 = z*g^2-x-x^2 := by ring

theorem second_moment (x q z : ℝ) (h : x+q=z) :
    1+2*x+q-z=1+x := by linarith

theorem damping_remainder {c x : ℝ} (hc : c ≤ 1) (hx : 0 ≤ x) :
    c*x/(1+(1-c)*x)-(c*x-(1-c)*x^2) =
    (1-c)^2*x^2*(1+x)/(1+(1-c)*x) := by
  have hp : 0 ≤ 1-c := sub_nonneg.mpr hc
  have hd : 0 < 1+(1-c)*x := by positivity
  field_simp
  ring

theorem damping_slope {c x y : ℝ} (hc : c ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    c*x/(1+(1-c)*x)-c*y/(1+(1-c)*y) =
       c*(x-y)/((1+(1-c)*x)*(1+(1-c)*y)) := by
  have hp : 0 ≤ 1-c := sub_nonneg.mpr hc
  have ht : 0 < 1+(1-c)*x := by positivity
  have hu : 0 < 1+(1-c)*y := by positivity
  field_simp
  ring

theorem reaction_difference (s t x y g : ℝ) :
    -s/2*(x^2-g^2)+t/2*(y^2-g^2)+t/2*(x+y)*(x-y) =
      (t-s)/2*(x^2-g^2) := by ring

theorem slope_strict {z a p : ℝ} (h : 0 < z) (ha : 0 < p)
    (hdec : 2*z*p-a < 0) : 0 < 2*z*p ∧ 2*z*p < a := by
  exact ⟨by positivity, by linarith⟩

theorem divide_kernel {z u : ℝ} (hz : 0 < z) (hu : 0 ≤ u) :
    z/(1+z*u)=z-z^2*u/(1+z*u) := by
  have hp : 0 < 1+z*u := by positivity
  field_simp
  ring

theorem sibling_normalization (s t : ℝ) :
    (s+t)+(2-s-t)=2 ∧ (s+t)+2*(2-s-t)=4-s-t := by
  constructor <;> ring

theorem leaf_inequality {s u t : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : 0 < t)
    (hm : t ≤ 1) : s*u ≤ s*u/t^2 := by
  apply (le_div_iff₀ (by positivity : 0 < t^2)).mpr
  have h : t^2 ≤ 1 := by nlinarith
  exact mul_le_of_le_one_right (by positivity) h

theorem branching_constant {n : ℝ} (hn : 2 ≤ n) :
    (1:ℝ)/5 ≤ (n-1)/(2*n+1) := by
  apply (le_div_iff₀ (by linarith : 0 < 2*n+1)).mpr
  linarith

theorem finite_difference (p t a : ℝ) :
    1-(2*p-(1+a*t)*p^2)*(1+a*t) = (1-(1+a*t)*p)^2 := by ring

theorem tangent_gap (u m z : ℝ) :
    (1+z*m)^2-(1+z*m)*(1+z*u)+z*(u-m)*(1+z*u)=z^2*(u-m)^2 := by ring

theorem bracket_order {z m n : ℝ} (hz : 0 < z) (hm : 0 < m)
    (h : m^2 < n) :
    1/(1+z*m) < 1-z*m^2/(m+z*n) := by
  have hn : 0 < n := lt_of_le_of_lt (sq_nonneg _) h
  have hp : 0 < 1+z*m := by positivity
  have hq : 0 < m+z*n := by positivity
  have hd := mul_pos (show 0 < z^2*m by positivity) (sub_pos.mpr h)
  have eq1 : 1-z*m^2/(m+z*n)=(m+z*n-z*m^2)/(m+z*n) := by
    rw [sub_div, div_self hq.ne']
  rw [eq1, div_lt_div_iff₀ hp hq]
  linarith only [hd]

theorem half_plane (x y a : ℝ) :
    (x+2*a)^2+y^2-(x^2+y^2) = 4*a*(x+a) := by ring

theorem amgm_step (x y : ℝ) :
    2*x*y ≤ x^2+y^2 := by nlinarith [sq_nonneg (x-y)]

theorem triangle_det (s r x y : ℝ) :
    8*r+2*(2-s-r)*(r-r*x)*(r*y-r)-2*(r*y-r)^2-2*(r-r*x)^2-2*r*(2-s-r)^2 =
       2*r*((4-r-s)*(s+r*(x+y))+(r+s)*r*x*y-r*(x+y)^2) := by ring

theorem triangle_rescale (s r x y : ℝ) :
    (4-r-r*s*x)*(r*s*x+r*(x+x*y))+(r+r*s*x)*r*x*(x*y)-r*(x+x*y)^2 =
    r*x*((4-r-r*s*x)*(s+1+y)+r*(1+s*x)*x*y-x*(1+y)^2) := by ring

theorem ellipse_lower :
    1/4 < (7:ℝ)-5*((7/4+4/7)/2)^2 := by norm_num

theorem ellipse_upper :
    (32:ℝ)*((1+(7/4+4/7)/2)/2)^6*16 < 1024 := by norm_num

theorem exponent_balance (j m : ℝ) :
    m/2-2*(m-j)/3 = -m/6+2*j/3 := by ring

theorem floor_comparison {x d t : ℝ} (hd : d ≤ x) :
    x^2-2*t*x ≥ d^2-2*t*d-(max (t-d) 0)^2 := by
  rcases le_total d t with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith [sq_nonneg (x-t)]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ x+d-2*t by linarith)]

theorem floor_optimum {x c q m t : ℝ}
    (h : x-2*t*x ≥ -2*t*c-q) (ht : 1 < 2*t) (he : q ≤ m) :
    x-c ≤ (c+m)/(2*t-1) := by
  apply (le_div_iff₀ (by linarith : 0 < 2*t-1)).mpr
  linarith

theorem lower_step {a h b : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hle : a ≤ b) :
    a/(1+h*a) ≤ b/(1+h*b) := by
  have hb := ha.trans hle
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem conditional_gain {l : ℝ} (hl : 0 ≤ l) (hh : l ≤ 1/3) :
    (1-l)^2*(2+4*l) ≤ 2 ∧ 27/40 ≤ 9/(4*(2+4*l)) := by
  constructor
  · nlinarith only [mul_nonneg (sq_nonneg l) (show 0 ≤ 6-4*l by linarith)]
  · apply (le_div_iff₀ (by positivity : 0 < 4*(2+4*l))).mpr
    linarith

#print axioms change_variables
#print axioms second_moment
#print axioms damping_remainder
#print axioms damping_slope
#print axioms reaction_difference
#print axioms slope_strict
#print axioms divide_kernel
#print axioms sibling_normalization
#print axioms leaf_inequality
#print axioms branching_constant
#print axioms finite_difference
#print axioms tangent_gap
#print axioms bracket_order
#print axioms half_plane
#print axioms amgm_step
#print axioms triangle_det
#print axioms triangle_rescale
#print axioms ellipse_lower
#print axioms ellipse_upper
#print axioms exponent_balance
#print axioms floor_comparison
#print axioms floor_optimum
#print axioms lower_step
#print axioms conditional_gain

end StieltjesStrength
