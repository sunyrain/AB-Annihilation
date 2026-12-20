import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Scalar lemmas for Quartic-Response.tex. The central cancellation (33)
   includes jumps with the midpoint convention. Analytic bounds are separate. -/
namespace QuarticResponse

noncomputable def sg (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

noncomputable def layer (x v : ℝ) : ℝ := |x+v|-sg x*(x+v)

theorem sg_pos {x : ℝ} (h : 0 < x) : sg x = 1 := by
  rw [sg, if_pos h]

theorem sg_neg {x : ℝ} (h : x < 0) : sg x = -1 := by
  rw [sg, if_neg (not_lt.mpr (le_of_lt h)), if_pos h]

theorem sg_zero : sg 0 = 0 := by simp [sg]

theorem sg_odd (x : ℝ) : sg (-x) = -sg x := by
  rcases lt_trichotomy 0 x with h | h | h
  · rw [sg_pos h, sg_neg (neg_neg_of_pos h)]
  · rw [← h, neg_zero, sg_zero, neg_zero]
  · rw [sg_neg h, sg_pos (neg_pos.mpr h), neg_neg]

theorem sg_scale {a : ℝ} (ha : 0 < a) (x : ℝ) : sg (a*x) = sg x := by
  rcases lt_trichotomy 0 x with h | h | h
  · rw [sg_pos h, sg_pos (mul_pos ha h)]
  · rw [← h, mul_zero]
  · rw [sg_neg h, sg_neg (mul_neg_of_pos_of_neg ha h)]

theorem sg_id (x : ℝ) : sg x*x=|x| := by
  rcases lt_trichotomy 0 x with h | h | h
  · rw [sg_pos h, one_mul, abs_of_pos h]
  · rw [← h, mul_zero, abs_zero]
  · rw [sg_neg h, neg_one_mul, abs_of_neg h]

theorem sg_abs (x : ℝ) : sg x*|x|=x := by
  rcases lt_trichotomy 0 x with h | h | h
  · rw [sg_pos h, one_mul, abs_of_pos h]
  · rw [← h, abs_zero, mul_zero]
  · rw [sg_neg h, abs_of_neg h, neg_one_mul, neg_neg]

theorem layer_eq (x z : ℝ) : layer x z=|x+z|-|x|-sg x*z := by
  rw [layer, ← sg_id x]; ring

theorem layer_even (x z : ℝ) : layer (-x) (-z)=layer x z := by
  rw [layer, layer, sg_odd, ← neg_add, abs_neg]; ring

theorem layer_add (x y z : ℝ) :
    layer x y + z*(sg (x+y)-sg x) + layer (x+y) z = layer x (y+z) := by
  rw [layer_eq, layer_eq, layer_eq, show x+y+z=x+(y+z) by ring]; ring

theorem layer_pos {x z : ℝ} (hx : 0 < x) (hz : 0 ≤ x+z) :
    layer x z=0 := by rw [layer, sg_pos hx, one_mul, abs_of_nonneg hz, sub_self]

theorem layer_neg {x z : ℝ} (hx : x < 0) (hz : x+z ≤ 0) :
    layer x z=0 := by rw [layer, sg_neg hx, neg_one_mul, abs_of_nonpos hz, sub_self]

theorem cancel_positive {x : ℝ} (hx : 0 < x) (v z : ℝ) :
    (sg (x+z)-sg x)*layer (v-x) (x+z)+(sg x-sg (x-v))*layer v z=0 := by
  rcases lt_trichotomy v x with h | h | h
  · rw [sg_pos hx, sg_pos (sub_pos.mpr h), sub_self, zero_mul, add_zero]
    rcases lt_or_ge 0 (x+z) with hz | hz
    · rw [sg_pos hz, sub_self, zero_mul]
    · rw [layer_neg (sub_neg.mpr h) (by linarith : v-x+(x+z) ≤ 0), mul_zero]
  · subst v
    rw [sub_self, sg_zero, layer, layer, sg_zero, sg_pos hx, zero_add]
    linarith only [sg_abs (x+z)]
  · have hv := hx.trans h
    rw [sg_pos hx, sg_neg (sub_neg.mpr h)]
    rcases le_or_gt 0 (x+z) with hz | hz
    · rw [layer_pos (sub_pos.mpr h) (by linarith : 0 ≤ v-x+(x+z)),
          layer_pos hv (by linarith : 0 ≤ v+z), mul_zero, mul_zero, add_zero]
    · rw [sg_neg hz, layer, layer, sg_pos (sub_pos.mpr h), sg_pos hv,
          show v-x+(x+z)=v+z by ring]
      ring

theorem cancel {x : ℝ} (hx : x ≠ 0) (v z : ℝ) :
    (sg (x+z)-sg x)*layer (v-x) (x+z)+(sg x-sg (x-v))*layer v z=0 := by
  rcases lt_or_gt_of_ne hx with h | h
  · have hp := cancel_positive (neg_pos.mpr h) (-v) (-z)
    rw [← neg_add, show -v- -x = -(v-x) by ring, show -x- -v = -(x-v) by ring,
        sg_odd, sg_odd, sg_odd, layer_even, layer_even] at hp
    linarith only [hp]
  · exact cancel_positive h v z

theorem pair_rewrite {x a : ℝ} (hx : x ≠ 0) (ha : 0 < a) (y b c r : ℝ) :
    (sg (x+r*b)-sg x)*layer (y-a*x) (a*x+r*c)+(sg x-sg (x-a*y))*layer y (r*c) =
      (sg (x+r*b)-sg (a*x+r*c))*layer (y-a*x) (a*x+r*c)+
      (sg (a*x-y)-sg (x-a*y))*layer y (r*c) := by
  have hp := cancel (mul_ne_zero (ne_of_gt ha) hx) y (r*c)
  rw [sg_scale ha] at hp
  linarith only [hp]

theorem switch_bound {x y : ℝ} (h : sg x ≠ sg y) : |x| ≤ |x-y| := by
  rcases lt_trichotomy 0 x with hx | hx | hx
  · have hy : y ≤ 0 := le_of_not_gt (fun hv => h ((sg_pos hx).trans (sg_pos hv).symm))
    rw [abs_of_pos hx, abs_of_nonneg (by linarith : 0 ≤ x-y)]
    linarith
  · rw [← hx, abs_zero]
    exact abs_nonneg _
  · have hy : 0 ≤ y := le_of_not_gt (fun hv => h ((sg_neg hx).trans (sg_neg hv).symm))
    rw [abs_of_neg hx, abs_of_nonpos (by linarith : x-y ≤ 0)]
    linarith

theorem first_switch {a r x b c : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (h : sg (x+r*b) ≠ sg (a*x+r*c)) : |a*x+r*c| ≤ r*|c-a*b| := by
  have hp : sg (a*x+r*c) ≠ sg (a*(x+r*b)) := by rw [sg_scale ha]; exact Ne.symm h
  have hf := switch_bound hp
  rw [show a*x+r*c-a*(x+r*b)=r*(c-a*b) by ring, abs_mul, abs_of_nonneg hr] at hf
  exact hf

theorem second_switch {a x y : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (h : sg (a*x-y) ≠ sg (x-a*y)) : |y-a*x| ≤ (1-a^2)*|y| := by
  have hp : sg (a*x-y) ≠ sg (a*(x-a*y)) := by rw [sg_scale ha]; exact h
  have hf := switch_bound hp
  have hn : 0 ≤ 1-a^2 := by linarith only [mul_le_mul_of_nonneg_right ha' ha.le, ha']
  rw [show a*x-y-a*(x-a*y) = -((1-a^2)*y) by ring, abs_neg, abs_mul, abs_of_nonneg hn,
      abs_sub_comm] at hf
  exact hf

theorem profile_diagonal (b c : ℝ) :
    2*b^3/3-2*b^2*c+2*b*c^2-2*c^3/3 = 2*(b-c)^3/3 := by ring

theorem profile_residual (a b c : ℝ) :
    2*a^2*b^3/3-2*a*b^2*c+2*b*c^2-2*a*c^3/3-2*(b-c)^3/3 =
       (1-a)*(2*c^3/3+2*b^2*c-2*(1+a)*b^3/3) := by ring

theorem density_quadratic (p : ℝ) :
    2*(p*(-p)^3/3+(-p)^4/4) = -p^4/6 := by ring

theorem flux_mean {r v u m : ℝ} (hu : u=v-r*m) (hz : u=0) :
    m-r*v=(1-r^2)*m := by
  have hv : v=r*m := by linarith
  rw [hv]; ring

theorem parity_square (p w d : ℝ) :
    (w-p*d)^2=w^2-2*p*w*d+p^2*d^2 := by ring

theorem centered_shift (r x w p d : ℝ) :
    r*x*d+r^2*w=r^2*(w-p*d)+r*(x+r*p)*d := by ring

theorem gain_exponents :
    (1:ℝ)+3/5+5/2=4+1/10 ∧ (2:ℝ)+3/5+3/2=4+1/10 := by constructor <;> ring

theorem regularity_exponent :
    (7/8:ℝ)^3*(7/64)=2401/32768 ∧ (1/16:ℝ)<2401/32768 := by
  constructor
  · ring
  · linarith

theorem kernel_cutoff_exponents :
    (3/2:ℝ)*(2/5)=3/5 ∧ (2/5:ℝ)+(3/2)*(1/5)=7/10 ∧
        (1:ℝ)-(3/2)*(1/4)=5/8 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem correlated_conditioning {a r : ℝ} (h : (1+a)*r=a) :
    (1-a^2)*r=a-a^2 := by
  calc
    _ = (1-a)*((1+a)*r) := by ring
    _ = _ := by rw [h]; ring

theorem finite_expansion (r m a b : ℝ) :
    (1-r^2)*(m+r^2*a+r^4*b) = m+r^2*(a-m)+r^4*(b-a)-r^6*b := by ring

theorem cutoff_overlap {r g h e : ℝ}
    (hf : |r^4*(g-h)| ≤ 2*r^4*e) (hr' : 0 < r) : |g-h| ≤ 2*e := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg hr'.le 4)] at hf
  exact le_of_mul_le_mul_left (by linarith only [hf] : r^4*|g-h| ≤ r^4*(2*e))
      (pow_pos hr' 4)

theorem level_centering {x a t q y w z : ℝ} (h : q+t*w=z) :
    (x+a*q+t*y)-x = a*z+t*(y-a*w) := by
  rw [← h]; ring

theorem perturbed_level {x y d : ℝ} (hy : |x+y| ≤ d) :
    |x| ≤ d+|y| := by
  have h := abs_sub (x+y) y
  rw [add_sub_cancel_right] at h
  linarith only [h,hy]

theorem monotone_inverse {x y f g : ℝ} (h : (y-x)/2 ≤ g-f) (h' : x < y) :
    f < g := by linarith

theorem surface_linear (p w d j : ℝ) :
    (j-d)*p^2+2*p*(2*w-p*d) = j*p^2+4*p*w-3*p^2*d := by ring

theorem surface_error (t p w d j : ℝ) :
    (1+t*j)*(p+t*(2*w-p*d))^2-(1+t*d)*(p^2+t*(j*p^2+4*p*w-3*p^2*d)) =
      t^2*((1+t*j)*(2*w-p*d)^2 + 2*j*p*(2*w-p*d) -
          d*(j*p^2+4*p*w-3*p^2*d)) := by ring

theorem surface_parity (p w d j : ℝ) :
    (j*p^2+4*p*w-3*p^2*d)+((-j)*p^2+4*p*(-w)-3*p^2*(-d))=0 := by ring

theorem ratio_curvature {t k m b c e f g : ℝ} (h : b+c=m*(1+k)+e) :
    (1-t^2)*(b+c)-2*t*f-(m+g)-m*k = e-t^2*(b+c)-2*t*f-g := by
  linarith only [h]

theorem quartic_secant (r h : ℝ) :
    (r+h)^4-r^4=4*r^3*h+h^2*(6*r^2+4*r*h+h^2) := by ring

theorem step_balance :
    (4:ℝ)+1/16-(1+1/32)=3+1/32 ∧ (1/33:ℝ)<1/32 := by
  constructor
  · ring
  · linarith

theorem rank_one_test {t g m n x s : ℝ}
    (hn : (1-t^2)*n=g*x+2*t*m)
    (hs : s=g*n+m-t*g*m+2*t*(n-g*(m+t*n))) :
    s-t^2*g*n-(1-t*g)*(2*t*n+m) = g^2*x := by
  have hz := congrArg (fun y : ℝ => g*y) hn
  dsimp only at hz
  linarith only [hs,hz]

end QuarticResponse

#print axioms QuarticResponse.sg_pos
#print axioms QuarticResponse.sg_neg
#print axioms QuarticResponse.sg_zero
#print axioms QuarticResponse.sg_odd
#print axioms QuarticResponse.sg_scale
#print axioms QuarticResponse.sg_id
#print axioms QuarticResponse.sg_abs
#print axioms QuarticResponse.layer_eq
#print axioms QuarticResponse.layer_even
#print axioms QuarticResponse.layer_add
#print axioms QuarticResponse.layer_pos
#print axioms QuarticResponse.layer_neg
#print axioms QuarticResponse.cancel_positive
#print axioms QuarticResponse.cancel
#print axioms QuarticResponse.pair_rewrite
#print axioms QuarticResponse.switch_bound
#print axioms QuarticResponse.first_switch
#print axioms QuarticResponse.second_switch
#print axioms QuarticResponse.profile_diagonal
#print axioms QuarticResponse.profile_residual
#print axioms QuarticResponse.density_quadratic
#print axioms QuarticResponse.flux_mean
#print axioms QuarticResponse.parity_square
#print axioms QuarticResponse.centered_shift
#print axioms QuarticResponse.gain_exponents
#print axioms QuarticResponse.regularity_exponent
#print axioms QuarticResponse.kernel_cutoff_exponents
#print axioms QuarticResponse.correlated_conditioning
#print axioms QuarticResponse.finite_expansion
#print axioms QuarticResponse.cutoff_overlap
#print axioms QuarticResponse.level_centering
#print axioms QuarticResponse.perturbed_level
#print axioms QuarticResponse.monotone_inverse
#print axioms QuarticResponse.surface_linear
#print axioms QuarticResponse.surface_error
#print axioms QuarticResponse.surface_parity
#print axioms QuarticResponse.ratio_curvature
#print axioms QuarticResponse.quartic_secant
#print axioms QuarticResponse.step_balance
#print axioms QuarticResponse.rank_one_test
