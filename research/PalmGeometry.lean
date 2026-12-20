import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Selected identities and inequalities in Palm-Geometry.tex.
   The Gaussian, analytical and scaling-limit arguments are separate. -/
namespace PalmGeometry

theorem shift_square (x y z : ℝ) :
    ((x+y-z)^2-x^2-y^2+z^2)/2 = (x-z)*(y-z) := by ring

theorem mixed_covariance (a b c d : ℝ) :
    a*b-a*d-c*b+c*d = (a-c)*(b-d) := by ring

theorem heat_ratio (x y h H : ℝ) :
    H*(H-h)*(x-y)^2-h*(H-h)*x^2+h*H*y^2 =
                    ((H-h)*x-H*y)^2 := by ring

theorem heat_ratio_nonnegative (x y h H : ℝ) :
    h*(H-h)*x^2 ≤ H*(H-h)*(x-y)^2+h*H*y^2 := by
  linarith [heat_ratio x y h H, sq_nonneg ((H-h)*x-H*y)]

theorem two_windows (s b c : ℝ) :
    (s+c)*(1+c*b)-(s+c*b)*(1+c)=c*(1-s)*(1-b) := by ring

theorem positive_covariance (s b c : ℝ) (hs : s ≤ 1)
    (hb : b ≤ 1) (hc : 0 ≤ c) :
    (s+c*b)*(1+c) ≤ (s+c)*(1+c*b) := by
  linarith [two_windows s b c, mul_nonneg hc
    (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hb))]

theorem reference_cost (τ α c v w : ℝ) (h : c*α=τ) :
    c*(α*w+α^2*v/2) = τ*w+τ*α*v/2 := by
  rw [← h]
  ring

theorem loss_remainder (c z : ℝ) (hc : 1 ≤ c) (hz : 0 ≤ z) :
    (1-c)*z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) hz

theorem last_segment (c z n G U e : ℝ)
    (hc : 1 ≤ c) (hz : 0 ≤ z) (h : U ≤ z-G+e) :
    c*(n-z)+G ≤ c*n-U+e := by linarith [loss_remainder c z hc hz]

theorem entropy_compare (X Y Z v : ℝ)
    (h : X ≤ Y+Z) (h' : Z ≤ Y+v) :
    X ≤ 2*Y+v := by linarith

theorem entropy_dual (x y z e : ℝ)
    (h : x/2-y/2 ≤ z+e/2) : x-y ≤ 2*z+e := by linarith

theorem negative_part (x : ℝ) :
    |x|=x+2*max (-x) 0 := by
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, max_eq_left (by linarith : 0 ≤ -x)]
    ring
  · rw [abs_of_nonneg h, max_eq_right (by linarith : -x ≤ 0)]
    ring

theorem logarithm_split (x y z : ℝ) :
    |x-z| ≤ |x-y|+|y-z| := by
  have h := abs_add_le (x-y) (y-z)
  rw [show x-y+(y-z) = x-z by ring] at h
  exact h

theorem heat_ball_lower (w m t c : ℝ)
    (hw : w ≤ c*m+t) (ht : 2*t ≤ w) :
    w/2 ≤ c*m := by linarith

theorem packing_cell (v m : ℝ)
    (hm : 0 < m) (hv : v ≤ m) : v/m ≤ 1 := by
  apply (div_le_iff₀ hm).mpr
  linarith

theorem mesh_upper (x a b c e : ℝ)
    (h : x ≤ a) (h1 : a ≤ b+e) (h2 : b ≤ c+e) :
    x-c ≤ 2*e := by linarith

theorem mesh_lower (x a b c e : ℝ)
    (h : a ≤ x) (h1 : b ≤ a+e) (h2 : c ≤ b+e) :
    c-x ≤ 2*e := by linarith

theorem large_radius (r h : ℝ) (hr : r ≤ 1) :
    -2*r+h*min r 1=-(4-2*h)*r/2 := by
  rw [min_eq_left hr]
  ring

theorem small_radius (r h : ℝ) (hr : 1 ≤ r) :
    (-2*r+h*min r 1)-(-2+h) = -2*(r-1) := by
  rw [min_eq_right hr]
  ring

theorem slope_range (h : ℝ) (hh : 0 ≤ h) (hu : h ≤ 1) :
    2 ≤ 4-2*h ∧ 4-2*h ≤ 4 := by constructor <;> linarith

theorem species_gap (r h : ℝ) :
    -2*r-(-2*r+h*min r 1) = -h*min r 1 := by ring

theorem ratio_error (f b t h d : ℝ)
    (hf : f ≤ -2*t+d/4) (hb : -2*t+h-d/4 ≤ b) :
    f-b ≤ -h+d/2 := by linarith

theorem cell_normalization (r t m : ℝ) :
    (r^2*t)^2*m = r^4*t^2*m := by ring

end PalmGeometry

#print axioms PalmGeometry.shift_square
#print axioms PalmGeometry.mixed_covariance
#print axioms PalmGeometry.heat_ratio
#print axioms PalmGeometry.heat_ratio_nonnegative
#print axioms PalmGeometry.two_windows
#print axioms PalmGeometry.positive_covariance
#print axioms PalmGeometry.reference_cost
#print axioms PalmGeometry.loss_remainder
#print axioms PalmGeometry.last_segment
#print axioms PalmGeometry.entropy_compare
#print axioms PalmGeometry.entropy_dual
#print axioms PalmGeometry.negative_part
#print axioms PalmGeometry.logarithm_split
#print axioms PalmGeometry.heat_ball_lower
#print axioms PalmGeometry.packing_cell
#print axioms PalmGeometry.mesh_upper
#print axioms PalmGeometry.mesh_lower
#print axioms PalmGeometry.large_radius
#print axioms PalmGeometry.small_radius
#print axioms PalmGeometry.slope_range
#print axioms PalmGeometry.species_gap
#print axioms PalmGeometry.ratio_error
#print axioms PalmGeometry.cell_normalization
