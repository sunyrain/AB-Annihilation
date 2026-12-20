import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Exact algebra for Relative-Locality.tex. The weak PDE inequalities, switching
   kernels, probability estimates and limits in the paper are analytic inputs. -/
namespace RelativeLocality

/-- The Gaussian radial operator in four space dimensions. -/
theorem radial_operator (γ a z A X : ℝ) :
    γ*(z*(a^2*X)+2*(-a*X))+z*(-a*X)+A*X =
    X*(A-2*a*γ-a*(1-a*γ)*z) := by
  ring

theorem narrow_lower {K γ z : ℝ} (hg : 1 ≤ γ) (hk : γ ≤ K) (hz : 0 ≤ z) :
    1 ≤ 2*K+1-2*γ+(γ-1)*z := by
  linarith only [hk, mul_nonneg (sub_nonneg.mpr hg) hz]

theorem wide_upper {γ a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (h : 0 ≤ a*γ) (h' : a*γ ≤ 1/2) (A : ℝ) :
    A-2*a*γ-a*(1-a*γ)*z ≤ A-a*z/2 := by
  linarith only [h, mul_le_mul_of_nonneg_left h' (mul_nonneg ha hz)]

theorem barrier_join {X Y P Q : ℝ} (hx : 0 ≤ X)
    (hp : 1 ≤ P) (hq : Y*Q ≤ X) : 0 ≤ X*P-Y*Q := by
  linarith only [hq, mul_le_mul_of_nonneg_left hp hx]

/-- The Fourier multiplier estimate for the tilted resolvent. -/
theorem tilt_bound {h s d : ℝ} (hd : d^2 ≤ h*s) :
    (2*h)^2+(2*d)^2 ≤ 4*h*(h+s) := by
  linarith only [hd]

/-- The entire excess over the resampling pairs consists of cross terms. -/
theorem four_reactions (a b c d u v w z : ℝ) :
    (a-u)*(b-v)+(c-w)*(d-z)
     -8*((a*b+u*v+c*d+w*z)/4-2*((a+u+c+w)/4)*((b+v+d+z)/4)) =
       (a+u)*(d+z)+(c+w)*(b+v) := by
  ring

theorem excess_paid {x y m c e h : ℝ}
    (hh : 0 ≤ h) (hid : x+y-8*(m-2*c*e) = h) :
    2*max (m-2*c*e) 0 ≤ (max x 0+max y 0)/4 := by
  have hr := le_max_left x (0:ℝ)
  have hs := le_max_left y (0:ℝ)
  have hp := le_max_right x (0:ℝ)
  have hq := le_max_right y (0:ℝ)
  have hm : max (m-2*c*e) 0 ≤ (max x 0+max y 0)/8 := by
    apply max_le
    · linarith only [hr, hs, hid, hh]
    · linarith only [hp, hq]
  linarith only [hm]

theorem larger_loss {a b u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : u ≤ a) (hb : v ≤ b) :
    (a-u)*(b-v) ≤ a*b-u*v := by
  linarith only [mul_nonneg (sub_nonneg.mpr ha) hv, mul_nonneg hu (sub_nonneg.mpr hb)]

private noncomputable def sgn (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

/-- Full pointwise sign inequality used after the convex approximation. -/
theorem two_field_sign {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2*max ((a-u)*(b-v)) 0 ≤ (sgn (a-u)+sgn (b-v))*(a*b-u*v) := by
  rcases lt_trichotomy u a with h|h|h
  · have hx := sub_pos.mpr h
    rcases lt_trichotomy v b with k|k|k
    · have hy := sub_pos.mpr k
      rw [max_eq_left (mul_nonneg hx.le hy.le)]
      simp only [sgn, if_pos hx, if_pos hy]
      linarith only [larger_loss hu hv h.le k.le]
    · subst v
      simp [sgn, hx]
      linarith only [mul_nonneg (sub_nonneg.mpr h.le) hb]
    · have hy := sub_neg.mpr k
      rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hx.le hy.le)]
      simp [sgn, hx, hy, not_lt.mpr hy.le]
  · subst u
    rcases lt_trichotomy v b with k|k|k
    · simp [sgn, sub_pos.mpr k]
      linarith only [mul_nonneg ha (sub_nonneg.mpr k.le)]
    · subst v
      simp
    · have hy := sub_neg.mpr k
      simp [sgn, hy, not_lt.mpr hy.le]
      linarith only [mul_nonneg ha (sub_nonneg.mpr k.le)]
  · have hx := sub_neg.mpr h
    rcases lt_trichotomy v b with k|k|k
    · have hy := sub_pos.mpr k
      rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg hx.le hy.le)]
      simp [sgn, hx, hy, not_lt.mpr hx.le]
    · subst v
      simp [sgn, hx, not_lt.mpr hx.le]
      linarith only [mul_nonneg (sub_nonneg.mpr h.le) hb]
    · have hy := sub_neg.mpr k
      rw [max_eq_left (mul_nonneg_of_nonpos_of_nonpos hx.le hy.le)]
      simp only [sgn, if_neg (not_lt.mpr hx.le), if_neg (not_lt.mpr hy.le), if_pos hx, if_pos hy]
      linarith only [larger_loss ha hb h.le k.le]

theorem corrected_loss {m c e h : ℝ} (he : 0 ≤ e) (hh : 0 ≤ h) :
    m-(2*max (m-2*c*e) 0)/2 ≤ 2*(c+h)*e := by
  linarith only [le_max_left (m-2*c*e) (0:ℝ), mul_nonneg hh he]

theorem corrected_forcing (u v u' v' h A B A' B' : ℝ) :
    (-v*A+u*B)-(-v'*A'+u'*B') -
     (-(v+v')/2*(A-A')+((u+u')/2+h)*(B-B')) =
       -(v-v')*(A+A')/2+(u-u')*(B+B')/2-h*(B-B') := by
  ring

theorem diffusion_cancellation (K c e g x y : ℝ) :
    (c+e)*g*(K*x-y)-(K*c+e)*g*(x-y) =
    (K-1)*g*(e*x+c*y) := by
  ring

/-- A nonnegative source estimate for the slower component. -/
theorem slow_laplacian {a b x : ℝ} (h : x^2 ≤ -a-b) (y : ℝ)
    (hb : -b ≤ x*y) : a ≤ y^2/4 := by
  linarith only [h, hb, sq_nonneg (2*x-y)]

theorem fast_laplacian {x n e f : ℝ} (hx : x ≤ e+f) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hn : e ≤ n) : e*x ≤ e^2+n*f := by
  linarith only [mul_le_mul_of_nonneg_left hx he, mul_le_mul_of_nonneg_right hn hf]

/-- The final coercive bound after multiplying by K(K+1). -/
theorem finite_contrast {c e m K : ℝ} (hk : 0 ≤ K) (hm : m ≤ 2*c*e) :
    K*(c+e)^2 ≤ (K+1)*(K*((c+e)^2-m)-(K-1)*e^2) := by
  have hp : 0 ≤ (K+1)*K := mul_nonneg (by linarith only [hk]) hk
  linarith only [mul_le_mul_of_nonneg_left hm hp, sq_nonneg (K*c-e)]

/-- The tilt estimate cleared of the positive denominator 16 M. -/
theorem tilt_localization (r : ℝ) : -2*r^2+8*r ≤ -r^2+16 := by
  linarith only [sq_nonneg (r-4)]

theorem lattice_distance {L a b d y : ℝ} (h : L ≤ a+b) (hs : b ≤ d+y)
    (hy : 0 ≤ y) (hd : 0 ≤ d) :
    max (L-a) 0 ^2 ≤ 2*(d^2+y^2) := by
  have ht : max (L-a) 0 ≤ d+y := max_le (by linarith only [h, hs]) (add_nonneg hd hy)
  nlinarith only [sq_nonneg (d-y), mul_nonneg (sub_nonneg.mpr ht)
    (add_nonneg (add_nonneg hd hy) (le_max_right (L-a) 0))]

end RelativeLocality

#print axioms RelativeLocality.radial_operator
#print axioms RelativeLocality.narrow_lower
#print axioms RelativeLocality.wide_upper
#print axioms RelativeLocality.barrier_join
#print axioms RelativeLocality.tilt_bound
#print axioms RelativeLocality.four_reactions
#print axioms RelativeLocality.excess_paid
#print axioms RelativeLocality.larger_loss
#print axioms RelativeLocality.two_field_sign
#print axioms RelativeLocality.corrected_loss
#print axioms RelativeLocality.corrected_forcing
#print axioms RelativeLocality.diffusion_cancellation
#print axioms RelativeLocality.slow_laplacian
#print axioms RelativeLocality.fast_laplacian
#print axioms RelativeLocality.finite_contrast
#print axioms RelativeLocality.tilt_localization
#print axioms RelativeLocality.lattice_distance
