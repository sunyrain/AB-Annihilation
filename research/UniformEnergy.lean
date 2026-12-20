import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Scalar and order identities in Uniform-Energy.tex. The continuum,
   stochastic and compactness proofs are not formalized. -/
namespace UniformEnergy

theorem strict_margin (r : ℝ) :
    (1+r^2)-2*r=(1-r)^2 := by ring

theorem margin_positive (r : ℝ) (hr : r < 1) :
    2*r < 1+r^2 := by
  linarith [strict_margin r, mul_pos (sub_pos.mpr hr) (sub_pos.mpr hr)]

theorem squared_margin (k : ℝ) :
    (1+k/2)^2-2*k=(1-k/2)^2 := by ring

theorem scaled_flux (a b β : ℝ) :
    (a-β*b)-(a-b)=(1-β)*b := by ring

theorem early_heat_eq (x j β : ℝ) :
    (x-j)-β*x=(1-β)*x-j := by ring

theorem early_potential (a b x y β : ℝ) :
    a-b+(1-β)*(x-y)=a+(1-β)*x-(b+(1-β)*y) := by ring

theorem early_upper (a b x y β : ℝ) (hb : 0 ≤ b) (hy : 0 ≤ y)
    (hβ : β ≤ 1) :
    a-b+(1-β)*(x-y) ≤ a+(1-β)*x := by
  linarith [mul_nonneg (sub_nonneg.mpr hβ) hy]

theorem screened_young (x y : ℝ) :
    -x^2+x*y ≤ y^2/4 := by nlinarith [sq_nonneg (2*x-y)]

theorem potential_cross (m a d : ℝ) (hm : 0 < m)
    (h : (a*m)^2 ≤ (a*m)*d^2) (ha : 0 < a) :
    a*m ≤ d^2 := by
  by_contra h'
  have hpos : 0 < a*m := mul_pos ha hm
  have hn : 0 < a*m*(a*m-d^2) :=
    mul_pos hpos (sub_pos.mpr (lt_of_not_ge h'))
  linarith

theorem resolvent_cross (s t : ℝ) :
    2*s*t ≤ s^2+t^2 := by nlinarith [sq_nonneg (s-t)]

theorem potential_sum (g h v a : ℝ) (hg : g ≤ a) (hh : h ≤ a)
    (hv : v ≤ a) : g+h+v ≤ 3*a := by linarith

theorem heat_comparison (x y h H : ℝ) :
    H*(H-h)*(x-y)^2-h*(H-h)*x^2+h*H*y^2=
      ((H-h)*x-H*y)^2 := by ring

theorem heat_comparison_nonnegative (x y h H : ℝ) :
    h*(H-h)*x^2 ≤ H*(H-h)*(x-y)^2+h*H*y^2 := by
  linarith [heat_comparison x y h H, sq_nonneg ((H-h)*x-H*y)]

theorem sum_lags (x y z : ℝ) (h : x ≤ 4*y) (h' : y ≤ z) :
    x ≤ 4*z := by linarith

theorem ito_potential (a b β j : ℝ) :
    ((a-b)-j)+β*(a-b)=(1+β)*(a-b)-j := by ring

theorem ito_integral (b d j z β : ℝ) (h : b=(1+β)*d-j+z) :
    (1+β)*d=b+j-z := by linarith

theorem loss_lower (a d I c : ℝ) (ha : c*I ≤ a)
    (hd : d ≤ c*I/2) : c*I/2 ≤ a-d := by linarith

theorem subdivision (d n β v : ℝ) (h : n*d=β*v) (A : ℝ) :
    n*(d*A)=β*v*A := by rw [← mul_assoc, h]

theorem charge_product (a b β : ℝ) :
    (a-b)*(a-β*b)=a^2+β*b^2-(1+β)*a*b := by ring

theorem charge_upper (a b β : ℝ) (hβ : 0 ≤ β) :
    (1+β)*a*b-a^2 ≥ -(a-b)*(a-β*b) := by
  linarith [charge_product a b β, mul_nonneg hβ (sq_nonneg b)]

theorem energy_contradiction (v w c m : ℝ) (hw : 0 ≤ w)
    (hd : w-v ≤ c+8*m-m^2/4) :
    m^2/4 ≤ c+8*m+v := by linarith

theorem smoothed_charge_variance (x y : ℝ) :
    (x-y)^2 ≤ 2*x^2+2*y^2 := by nlinarith [sq_nonneg (x+y)]

theorem centered_product (x u : ℝ) :
    x*(x-u)=(x-u)^2+u*(x-u) := by ring

theorem centered_tail (x μ H : ℝ) (hx : 0 ≤ x) (h : x-μ ≤ H) :
    x*(x-μ) ≤ H*x := by linarith [mul_le_mul_of_nonneg_left h hx]

theorem product_error (x b y : ℝ) :
    x*(b-y)=x*b-x*y := by ring

theorem positive_kernel (x b y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*(b-y) ≤ x*b := by linarith [mul_nonneg hx hy]

theorem drift_shift (μ m x l : ℝ) :
    l-μ-x=(m*l-μ)-(m-1)*l-x := by ring

theorem moving_lag_derivative (x y j z : ℝ) :
    (x-y)-j-z*y=x-(1+z)*y-j := by ring

theorem moving_lag_formula (x y j z b : ℝ)
    (h : b=(x-y)-j-z*y) : (1+z)*y=x-b-j := by linarith

theorem moving_lag_change (r z : ℝ) (h : z*(1-r)=r) :
    (1+z)*(1-r)=1 := by linarith

theorem moving_lag_bound (x y j z b a : ℝ)
    (h : (1+z)*y=x-b-j) (hb : b ≤ a) (hj : j ≤ 32*a) :
    x-33*a ≤ (1+z)*y := by linarith

theorem bridge_lower (u r β t : ℝ) (hu : 0 ≤ u) (hr : 2*u ≤ r)
    (hb : 0 ≤ β) (ht : 0 ≤ t) :
    (u+β*t)*r ≤ 2*(u*(r-u)+β*(t+u)*r) := by
  have hR : 0 ≤ r := by linarith
  have h1 : 0 ≤ u*(r-2*u) := mul_nonneg hu (by linarith)
  linarith [mul_nonneg (mul_nonneg hb ht) hR,
            mul_nonneg (mul_nonneg hb hu) hR]

theorem overlap_step (d q k e : ℝ) (hk : 0 ≤ k) (hq : d-5*e ≤ q) :
    d-k*q ≤ (1-k)*d+5*k*e := by
  linarith [mul_le_mul_of_nonneg_left hq hk]

theorem overlap_induction (d k e r : ℝ)
    (hd : d ≤ r+5*e) (hk : k ≤ 1) :
    (1-k)*d+5*k*e ≤ (1-k)*r+5*e := by
  linarith [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hk)]

theorem newton_response (x y z : ℝ) :
    (x-y)-(z-y)=x-z := by ring

theorem newton_sandwich (a b c : ℝ) (h : a ≤ b) (h' : b ≤ c) :
    0 ≤ -(a-b) ∧ -(a-b) ≤ c-a := by constructor <;> linarith

theorem switched_drift (d p : ℝ) (hd : d ≤ 1) (hp : 0 ≤ p) :
    0 ≤ p-d*p := by linarith [mul_nonneg (sub_nonneg.mpr hd) hp]

end UniformEnergy
#print axioms UniformEnergy.strict_margin
#print axioms UniformEnergy.margin_positive
#print axioms UniformEnergy.squared_margin
#print axioms UniformEnergy.scaled_flux
#print axioms UniformEnergy.early_heat_eq
#print axioms UniformEnergy.early_potential
#print axioms UniformEnergy.early_upper
#print axioms UniformEnergy.screened_young
#print axioms UniformEnergy.potential_cross
#print axioms UniformEnergy.resolvent_cross
#print axioms UniformEnergy.potential_sum
#print axioms UniformEnergy.heat_comparison
#print axioms UniformEnergy.heat_comparison_nonnegative
#print axioms UniformEnergy.sum_lags
#print axioms UniformEnergy.ito_potential
#print axioms UniformEnergy.ito_integral
#print axioms UniformEnergy.loss_lower
#print axioms UniformEnergy.subdivision
#print axioms UniformEnergy.charge_product
#print axioms UniformEnergy.charge_upper
#print axioms UniformEnergy.energy_contradiction
#print axioms UniformEnergy.smoothed_charge_variance
#print axioms UniformEnergy.centered_product
#print axioms UniformEnergy.centered_tail
#print axioms UniformEnergy.product_error
#print axioms UniformEnergy.positive_kernel
#print axioms UniformEnergy.drift_shift
#print axioms UniformEnergy.moving_lag_derivative
#print axioms UniformEnergy.moving_lag_formula
#print axioms UniformEnergy.moving_lag_change
#print axioms UniformEnergy.moving_lag_bound
#print axioms UniformEnergy.bridge_lower
#print axioms UniformEnergy.overlap_step
#print axioms UniformEnergy.overlap_induction
#print axioms UniformEnergy.newton_response
#print axioms UniformEnergy.newton_sandwich
#print axioms UniformEnergy.switched_drift
