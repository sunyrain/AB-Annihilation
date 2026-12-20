import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Selected deterministic implications for Phase-Fraction.tex.
   The Gaussian and PDE steps, and the certified spectral moments, are separate. -/
namespace PhaseFraction

theorem heat_angle (p h f x : ℝ) (hf : f = p^2+h^2-2*x)
    (hx : 3*x ≤ p*h) : 8*p^2 ≤ 9*f ∧ 8*h^2 ≤ 9*f := by
  constructor
  · nlinarith [sq_nonneg (p-3*h)]
  · nlinarith [sq_nonneg (h-3*p)]

theorem mixed_same_sign (u v a : ℝ) :
    u*(a*v)+v*(a*u) = 2*a*u*v := by ring

theorem mixed_unequal (p q a b : ℝ) :
    p*(b*q)+q*(a*p) = (a+b)*p*q := by ring

theorem weighted_products (x y : ℝ) :
    (x+y)^2+(x-y)^2 = 2*(x^2+y^2) := by ring

theorem phase_mass_square (m t w z : ℝ) (h : z^2 = w^2-4*m^2) :
    (w-t*z)^2 - 4*m^2*(1-t^2) = (z-t*w)^2 := by
  linear_combination (t^2-1)*h

theorem energy_resolve (p n r : ℝ) :
    (1+r)*p+(1-r)*n = (1-r)*(p+n)+2*r*p := by ring

theorem flux_identity (p n r M : ℝ) :
    (1+r)^2*p+(1-r)^2*n+r^2*M^2 =
      r^2*M^2-(1+r)*(1-r)*(p+n)+2*((1+r)*p+(1-r)*n) := by ring

theorem positive_energy_negative {r U W p : ℝ} (hr : 0 < r) (h : r < 1)
    (hu : 0 < U) (hw : W ≤ 0) (hp : W = (1-r)*U+2*r*p) : p < 0 := by
  by_contra! hp'
  linarith [mul_pos (sub_pos.mpr h) hu, mul_nonneg hr.le hp']

theorem support_forces_bias {s m d q : ℝ}
    (hd : 0 < d) (hq : q < 0) (h : -s*m^2 ≤ d*q) : 0 < s := by
  by_contra! hs
  linarith [mul_nonneg (neg_nonneg.mpr hs) (sq_nonneg m),
            mul_neg_of_pos_of_neg hd hq]

theorem support_comparison (r U W V n M : ℝ)
    (hv : V = r^2*M^2-(1+r)*(1-r)*U+2*W)
    (hn : 2*r*n = (1+r)*U-W) :
    2*r*(1-r)*n = r^2*M^2-(V-(1+r)*W) := by
  linear_combination hv + (1-r)*hn

theorem normal_ratio {x d h a b : ℝ}
    (hd : h-d=x) (h1 : b*x < (a-b)*d) : b*h < a*d := by
  nlinarith [congrArg (fun v : ℝ => b*v) hd]

theorem cone_square {x y w c : ℝ} (hc : 0 ≤ c) (hw : 3*w ≤ x*y) :
    0 ≤ c^2*x^2+y^2-6*c*w := by
  nlinarith [sq_nonneg (c*x-y), mul_le_mul_of_nonneg_left hw hc]

theorem cone_upper (a U V W l : ℝ) :
    V-a*W+l*a*(a*U-W) = V+l*a^2*U-(1+l)*a*W := by ring

theorem upper_rearrange (r U W V n M l : ℝ)
    (hv : V = r^2*M^2-(1+r)*(1-r)*U+2*W)
    (hn : 2*r*n = (1+r)*U-W) :
    2*r*(1-r-l*(1+r))*n = r^2*M^2-(V-(1+r)*W+l*(1+r)*((1+r)*U-W)) := by
  linear_combination hv + (1-r-l*(1+r))*hn

theorem mills_rewrite (r x p l : ℝ) :
    x*(1-r-l*(1+r))-2*r*(p-x*(1-r)/2) = x*(1-l-r*(r+l))-2*r*p := by ring

theorem lower_rearrange (r b c U W V p M : ℝ)
    (hv : V = r^2*M^2-(2-b)*b*U+2*W) (hw : W=b*U+2*r*p) :
    c^2*U+V-6*c*W = r^2*M^2+(c^2-6*b*c+b^2)*U-2*r*(6*c-2)*p := by
  linear_combination hv + (2-6*c)*hw

theorem strict_lower {r D M p c : ℝ} (hr : 0 < r) (hc : 2 < 6*c)
    (hd : M^2 < D) (h : r^2*D ≤ r^2*M^2-2*r*(6*c-2)*p) : p < 0 := by
  by_contra! hp
  linarith [mul_lt_mul_of_pos_left hd (mul_self_pos.mpr hr.ne'),
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr.le)
              (sub_nonneg.mpr hc.le)) hp, show r*r*D=r^2*D by ring,
            show r*r*M^2=r^2*M^2 by ring]

theorem mean_minimum (M mu e : ℝ) :
    (1-e)*((M-mu)^2-e*M^2)+e*mu^2 = ((1-e)*M-mu)^2 := by ring

theorem spectral_angle {A B C x y t : ℝ} (ha : 0 < A) (hc : 0 ≤ C)
    (hb : C^2 ≤ 9*A*B) (ht : 3*t ≤ x*y) :
    0 ≤ A*x^2+B*y^2-2*C*t := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 9*A by linarith)
  nlinarith [sq_nonneg (3*A*x-C*y), mul_le_mul_of_nonneg_right hb (sq_nonneg y),
             mul_le_mul_of_nonneg_left ht (mul_nonneg ha.le hc)]

theorem spectral_secant {u l x : ℝ} (h1 : l ≤ x) (h2 : x ≤ u) :
    u*l ≤ x*(u+l-x) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem cubic_inverse_one (a b c : ℝ) :
    18*(a+b+c)-9*(2*a+4*b+8*c)+2*(3*a+9*b+27*c) = 6*a := by ring

theorem cubic_inverse_two (a b c : ℝ) :
    -15*(a+b+c)+12*(2*a+4*b+8*c)-3*(3*a+9*b+27*c) = 6*b := by ring

theorem cubic_inverse_three (a b c : ℝ) :
    3*(a+b+c)-3*(2*a+4*b+8*c)+(3*a+9*b+27*c) = 6*c := by ring

theorem cubic_taylor (x p q B J : ℝ) :
    -(B+J)-x*(2*p*q)/2+(x^2-1)*(-p)^3/6 =
         -B-x*p*q+(1-x^2)*p^3/6-J := by ring

theorem averaging_check (x mu : ℝ) :
    -x*mu*x+(1-x^2)*mu^3/6-mu/2*mu^2 =
       -mu^3/2-mu*x^2+(1-x^2)*mu^3/6 := by ring

end PhaseFraction

#print axioms PhaseFraction.heat_angle
#print axioms PhaseFraction.mixed_same_sign
#print axioms PhaseFraction.mixed_unequal
#print axioms PhaseFraction.weighted_products
#print axioms PhaseFraction.phase_mass_square
#print axioms PhaseFraction.energy_resolve
#print axioms PhaseFraction.flux_identity
#print axioms PhaseFraction.positive_energy_negative
#print axioms PhaseFraction.support_forces_bias
#print axioms PhaseFraction.support_comparison
#print axioms PhaseFraction.normal_ratio
#print axioms PhaseFraction.cone_square
#print axioms PhaseFraction.cone_upper
#print axioms PhaseFraction.upper_rearrange
#print axioms PhaseFraction.mills_rewrite
#print axioms PhaseFraction.lower_rearrange
#print axioms PhaseFraction.strict_lower
#print axioms PhaseFraction.mean_minimum
#print axioms PhaseFraction.spectral_angle
#print axioms PhaseFraction.spectral_secant
#print axioms PhaseFraction.cubic_inverse_one
#print axioms PhaseFraction.cubic_inverse_two
#print axioms PhaseFraction.cubic_inverse_three
#print axioms PhaseFraction.cubic_taylor
#print axioms PhaseFraction.averaging_check
