import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Selected scalar consequences of Layer-Cancellation.tex. The heat estimates,
   conditioning, existence of the fields and the limit theorems are analytic inputs. -/
namespace LayerCancellation

theorem flux_identity {r : ℝ} (hr : -1 ≤ r) (hr' : r ≤ 1) (x : ℝ) :
    |x + r * (|x|)| = |x| + r*x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg]
    linarith only [mul_le_mul_of_nonneg_right hr h]
  · rw [abs_of_nonpos h, abs_of_nonpos]
    · ring
    · linarith only [mul_le_mul_of_nonneg_right hr' (neg_nonneg.mpr h)]

theorem layer_support_pos {x b : ℝ} (h : |b| ≤ x) :
    |x+b| - |x| - b = 0 := by
  have hx := (abs_nonneg b).trans h
  have hp := (neg_le_abs b).trans h
  rw [abs_of_nonneg (show 0 ≤ x+b by linarith), abs_of_nonneg hx]
  ring

theorem layer_support_neg {x b : ℝ} (h : |b| ≤ -x) :
    |x+b| - |x| + b = 0 := by
  have hx := (abs_nonneg b).trans h
  have hp := (le_abs_self b).trans h
  rw [abs_of_nonpos (show x+b ≤ 0 by linarith), abs_of_nonpos (by linarith : x ≤ 0)]
  ring

theorem layer_lipschitz (x b c s : ℝ) (hs : |s| ≤ 1) :
    |(|x+b| - |x| - s*b) - (|x+c| - |x| - s*c)| ≤ 2*|b-c| := by
  rw [show (|x+b| - |x| - s*b) - (|x+c| - |x| - s*c) =
    (|x+b| - |x+c|) - s*(b-c) by ring]
  have h := abs_abs_sub_abs_le_abs_sub (x+b) (x+c)
  rw [show x+b-(x+c)=b-c by ring] at h
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith only [h, mul_le_mul_of_nonneg_right hs (abs_nonneg (b-c))]

theorem frozen_scale {a : ℝ} (ha : 0 ≤ a) (x b s : ℝ) :
    |a*x+a*b| - |a*x| - s*(a*b) = a*(|x+b|-|x|-s*b) := by
  rw [← mul_add, abs_mul, abs_mul, abs_of_nonneg ha]
  ring

theorem frozen_multiplier (a u v x y : ℝ) :
    u*(a+x)-v*(a+y) = a*(u-v) + u*(x-y)+(u-v)*y := by ring

theorem radial_coordinate {z t s y : ℝ} (hz : (1+t)*z=t-1) (hy : 2*(1+t)*s=y) :
    (1+t)^2*(1+z)*s = t*y := by
  calc
    _ = (1+t)*s*(1+t+(1+t)*z) := by ring
    _ = _ := by rw [hz, ← hy]; ring

theorem gradient_gap {d : ℝ} (hd : 3 ≤ d) (s z : ℝ) :
    (s^2+z^2)/4 ≤ (s^2-2*z*s+d*z^2)/2 := by
  linarith only [sq_nonneg (s-2*z), sq_nonneg z, mul_le_mul_of_nonneg_right hd (sq_nonneg z)]

theorem longitudinal_rate {b : ℝ} (hb : b ≤ 1) (s : ℝ) :
    b*(s+b^2) ≤ 3*(s^2+b^2)/2 := by
  linarith only [sq_nonneg (s-b), sq_nonneg s, mul_le_mul_of_nonneg_right hb (sq_nonneg b)]

theorem kernel_interpolation (b : ℝ) :
    (1-b/2)*(-1+b/2)+(b/2)*(-3/2+b/2) = -1+b/4 := by ring

theorem variance_reserve {a s z d : ℝ}
    (ha : 1+s+s^2/2+d*z^2/2 ≤ a) (hd : 3 ≤ d) :
    1+(1+z)*s+(s^2+z^2)/4 ≤ a := by
  linarith only [ha, gradient_gap hd s z]

theorem layer_resolution {z b e h : ℝ} (he : |e| ≤ h)
    (hz : |z+e| ≤ b) : |z| ≤ h+b := by
  have ha := abs_sub (z+e) e
  rw [add_sub_cancel_right] at ha
  linarith only [ha, he, hz]

theorem shifted_sign_input (a v g r y : ℝ) :
    a*(v+g+r*y) = a*(v+g)+a*r*y := by ring

theorem affine_inverse {r d x y w q : ℝ}
    (hq : (1+r*d)*q = -(r*y+r^2*w)) :
    (1+r*d)*x+r*y+r^2*w = (1+r*d)*(x-q) := by
  linarith only [hq]

theorem affine_distance {m x q e : ℝ} (hm : 1/2 ≤ m)
    (h : |m*(x-q)| ≤ e) : |x-q| ≤ 2*e := by
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ m)] at h
  linarith only [h, mul_le_mul_of_nonneg_right hm (abs_nonneg (x-q))]

theorem cutoff_excludes_middle {x w r : ℝ} (hw : |w| ≤ 2*|x|) (hx : |x| ≤ r^3) :
    |w| ≤ 2*r^3 := by linarith

theorem sign_layer_right {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 0) :
    |x| ≤ |x-y| := by
  rw [abs_of_nonneg hx, abs_of_nonneg (by linarith : 0 ≤ x-y)]
  linarith

theorem sign_layer_left {x y : ℝ} (hx : x ≤ 0) (hy : 0 ≤ y) :
    |x| ≤ |x-y| := by
  rw [abs_of_nonpos hx, abs_of_nonpos (by linarith : x-y ≤ 0)]
  linarith

theorem second_coordinate {s h e x : ℝ} (hx : 0 ≤ x) (hc : 2*h ≤ s)
    (he : -h*x ≤ e) : s*x/2 ≤ s*x+e := by
  linarith only [he, mul_le_mul_of_nonneg_right hc hx]

theorem interval_length {a b z h s : ℝ} (ha : z-h ≤ a) (hb : b ≤ z+h)
    (x : ℝ) (hs : s*x/2 ≤ b-a) : s*x ≤ 4*h := by linarith

theorem picard_flux (x r y w ell p : ℝ) :
    x+r*(y+r*w+ell)+r*p = x+r*y+r^2*w+r*ell+r*p := by ring

theorem first_tangent_split (t x r y s z p : ℝ) :
    (x+r*s*y+z)+r*t*(y+p) = x+2*r*s*y+z+r*(t-s)*y+r*t*p := by ring

theorem second_tangent_split (r t s u y z e : ℝ) :
    r*t*(y+2*r*z+e) =
      r*s*y+r*(u-s)*y+2*r^2*s*z+r*(t-u)*y+2*r^2*(t-s)*z+r*t*e := by ring

theorem threshold_shift {r d y w q : ℝ}
    (hq : (1+r*d)*q = -(r*y+r^2*w)) :
    (1+r*d)*(q+r*y) = r^2*(y*d-w) := by
  linarith only [hq]

theorem threshold_remainder {r d y w q : ℝ}
    (hq : (1+r*d)*q = -(r*y+r^2*w)) :
    (1+r*d)^2*(q*y+q^2*d/2+r*y^2-r^2*(3*y^2*d/2-y*w)) =
      r^3*d*(w-d*y)*(4*y+r*(w+3*d*y))/2 := by
  calc
    _ = (1+r*d)*q*((1+r*d)*y)+((1+r*d)*q)^2*d/2+
      (1+r*d)^2*(r*y^2-r^2*(3*y^2*d/2-y*w)) := by ring
    _ = _ := by rw [hq]; ring

theorem moving_parity (y w d : ℝ) :
    (3*y^2*d/2-y*w)+(3*y^2*(-d)/2-y*(-w)) = 0 := by ring

theorem amplitude_assembly {k a b m p r t c e : ℝ} (hk : k = a/2+b)
    (hp : p=2*r*m*b+t) (hc : c=m*r*a+e) : p+c = 2*m*r*k+(t+e) := by
  rw [hk,hp,hc]; ring

end LayerCancellation

#print axioms LayerCancellation.flux_identity
#print axioms LayerCancellation.layer_support_pos
#print axioms LayerCancellation.layer_support_neg
#print axioms LayerCancellation.layer_lipschitz
#print axioms LayerCancellation.frozen_scale
#print axioms LayerCancellation.frozen_multiplier
#print axioms LayerCancellation.radial_coordinate
#print axioms LayerCancellation.gradient_gap
#print axioms LayerCancellation.longitudinal_rate
#print axioms LayerCancellation.kernel_interpolation
#print axioms LayerCancellation.variance_reserve
#print axioms LayerCancellation.layer_resolution
#print axioms LayerCancellation.shifted_sign_input
#print axioms LayerCancellation.affine_inverse
#print axioms LayerCancellation.affine_distance
#print axioms LayerCancellation.cutoff_excludes_middle
#print axioms LayerCancellation.sign_layer_right
#print axioms LayerCancellation.sign_layer_left
#print axioms LayerCancellation.second_coordinate
#print axioms LayerCancellation.interval_length
#print axioms LayerCancellation.picard_flux
#print axioms LayerCancellation.first_tangent_split
#print axioms LayerCancellation.second_tangent_split
#print axioms LayerCancellation.threshold_shift
#print axioms LayerCancellation.threshold_remainder
#print axioms LayerCancellation.moving_parity
#print axioms LayerCancellation.amplitude_assembly
