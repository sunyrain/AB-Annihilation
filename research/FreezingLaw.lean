import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Scalar identities in Freezing-Law.tex. In particular, the entropy and
   capacity bounds and the stochastic limits need independent proofs. -/
namespace FreezingLaw

theorem retained_exponent :
    (7 : ℝ)*(1/16)-1 = -9/16 := by ring

theorem heat_coefficient (m β x : ℝ) :
    (m-β*x)+β*x = m := by ring

theorem backward (a m w β D T : ℝ)
    (ht : T-β*D = a-m-w) :
    a = m+w+(T-β*D) := by linarith

theorem forward (a b m w β D T : ℝ)
    (ht : T-β*D = a-m-w) (hd : (1-β)*D = a-b-w) :
    (1+β)*a = (1-β)*m+(1+β)*w+(1-β)*(T+β*D)+2*β*b := by
  linarith [congrArg (fun t => (1-β)*t) ht, congrArg (fun t => 2*β*t) hd]

theorem jensen_sign (J M m : ℝ)
    (h : J ≤ 0) (hm : m ≤ M) : M*J ≤ m*J := by
  exact mul_le_mul_of_nonpos_right hm h

theorem starting_ratio (M m : ℝ) (hM : 0 < M) (hm : 0 < m)
    (J : ℝ) (hJ : J ≤ 0) (h : m ≤ M) : J/m ≤ J/M := by
  apply (div_le_div_iff₀ hm hM).mpr
  linarith [jensen_sign J M m hJ h]

theorem tilted_variance (U W c : ℝ) :
    (W+U+2*c)/2 = W/2+U/2+c := by ring

theorem tilted_moment (p W : ℝ) :
    p^2*W/2-p*W/2 = p*(p-1)*W/2 := by ring

theorem fractional_margin (k q : ℝ) (h : q*(2-k) = 4) :
    2*(q-1)-k*q = 2 := by linarith

theorem fractional_strict (k q : ℝ) (hq : 1 < q)
    (h : q*(2-k) = 4) :
    k/(2*(q-1)) < 1/q := by
  apply (div_lt_div_iff₀ (by linarith : 0 < 2*(q-1)) (by linarith : 0 < q)).mpr
  linarith [fractional_margin k q h]

theorem entropy_budget (H n z l m : ℝ)
    (h : H+n*z = n+l-m) (hm : 0 ≤ m) :
    H+n*z ≤ n+l := by linarith

theorem energy_multiplier (M z r : ℝ) :
    4*M*(M+r)-((M+z)^2+4*z*r) =
    (M/2-z)*(2*M+M/2+z+4*r)+7*M^2/4+2*M*r := by ring

theorem energy_bound (M z r : ℝ)
    (hz : 0 ≤ z) (hr : 0 ≤ r) (hm : z ≤ M/2) :
    (M+z)^2+4*z*r ≤ 4*M*(M+r) := by
  have h : 0 ≤ M := by linarith
  linarith [energy_multiplier M z r, sq_nonneg M, mul_nonneg h hr,
    mul_nonneg (show 0 ≤ M/2-z by linarith)
      (show 0 ≤ 2*M+M/2+z+4*r by linarith)]

theorem energy_young (a b γ : ℝ) (h : 0 ≤ γ) (h' : γ ≤ 1) :
    -(γ*a^2)+γ*a*b ≤ b^2/2 := by
  linarith [mul_nonneg h (sq_nonneg (a-b)), mul_nonneg h (sq_nonneg a),
    mul_le_mul_of_nonneg_right h' (sq_nonneg b)]

theorem capacity_mean (D l : ℝ) :
    (l^2)^2*D = l^2*(D*l^2) := by ring

theorem capacity_size (d l : ℝ) :
    (d*l)*l = d*l^2 := by ring

theorem slow_split (a U b : ℝ) :
    a*b+b*(U-a) = U*b := by ring

theorem slow_exclusion (a U b c ε : ℝ)
    (h : c ≤ U) (hb : 0 ≤ b)
    (h1 : a*b ≤ ε) (h2 : b*(U-a) ≤ ε) :
    c*b ≤ 2*ε := by
  linarith [slow_split a U b, mul_le_mul_of_nonneg_right h hb]

theorem recurrence_square (x y : ℝ) :
    (x+y)^2 = x^2+y^2+2*x*y := by ring

theorem variational_quadratic (x r : ℝ) :
    1+x^2-(1-r^2+2*x*r) = (r-x)^2 := by ring

theorem variational_linear (x r : ℝ) :
    2*x-(1-r^2+2*x*r) = (1-r)^2+2*(x-1)*(1-r) := by ring

theorem linear_margin (x r : ℝ) (hx : 1 ≤ x) (hr : r ≤ 1) :
    1-r^2+2*x*r+(1-r)^2 ≤ 2*x := by
  linarith [variational_linear x r, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hr)]

theorem optimizer (x r : ℝ) (hr : r ≤ 1) :
    1-r^2+2*x*r+(min x 1-r)^2 ≤ 1-(min x 1)^2+2*x*min x 1 := by
  rcases le_total x 1 with hx | hx
  · rw [min_eq_left hx]
    exact le_of_eq (by ring)
  · rw [min_eq_right hx]
    linarith [linear_margin x r hx hr]

theorem entropy_shift (x r : ℝ) :
    (1-r^2)-(1-r^2+2*x*r) = -(2*x*r) := by ring

theorem saturated_cost (r : ℝ) :
    r^2-2*r*r+r^2 = 0 := by ring

end FreezingLaw

#print axioms FreezingLaw.retained_exponent
#print axioms FreezingLaw.heat_coefficient
#print axioms FreezingLaw.backward
#print axioms FreezingLaw.forward
#print axioms FreezingLaw.jensen_sign
#print axioms FreezingLaw.starting_ratio
#print axioms FreezingLaw.tilted_variance
#print axioms FreezingLaw.tilted_moment
#print axioms FreezingLaw.fractional_margin
#print axioms FreezingLaw.fractional_strict
#print axioms FreezingLaw.entropy_budget
#print axioms FreezingLaw.energy_multiplier
#print axioms FreezingLaw.energy_bound
#print axioms FreezingLaw.energy_young
#print axioms FreezingLaw.capacity_mean
#print axioms FreezingLaw.capacity_size
#print axioms FreezingLaw.slow_split
#print axioms FreezingLaw.slow_exclusion
#print axioms FreezingLaw.recurrence_square
#print axioms FreezingLaw.variational_quadratic
#print axioms FreezingLaw.variational_linear
#print axioms FreezingLaw.linear_margin
#print axioms FreezingLaw.optimizer
#print axioms FreezingLaw.entropy_shift
#print axioms FreezingLaw.saturated_cost
