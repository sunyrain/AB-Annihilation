import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two heat derivatives

This file starts with the Gaussian determinant polynomial. The proofs
differentiate the real power at (1,1) and specialize to the mixed kernel.
-/

noncomputable section
open Filter
namespace MixedHeat

def P (a b c u v : ℝ) := 1+u*a+v*b+u*v*c

private theorem derivU (a b c : ℝ) :
    HasDerivAt (fun u => P a b c u 1) (a+c) 1 := by
  have h := (hasDerivAt_id' (1:ℝ))
  simpa only [P, mul_one, one_mul] using
    (((h.mul_const a).const_add 1).add_const b).add (h.mul_const c)

private theorem derivV (a b c u : ℝ) :
    HasDerivAt (fun v => P a b c u v) (b+u*c) 1 := by
  have h := (hasDerivAt_id' (1:ℝ))
  simpa only [P, mul_one, one_mul] using
    ((h.mul_const b).const_add (1+u*a)).add ((h.const_mul u).mul_const c)

/-- The inner derivative is identified on a neighborhood of u = 1. -/
theorem bilinearDerivative (a b c : ℝ) (hp : P a b c 1 1 ≠ 0) :
    HasDerivAt (fun u => deriv (fun v => P a b c u v ^ (-3/2:ℝ)) 1)
      (P a b c 1 1 ^ (-5/2:ℝ) / (4*P a b c 1 1) *
        (15*(a+c)*(b+c)-6*c*P a b c 1 1)) 1 := by
  have hu := derivU a b c
  have hp' := hu.continuousAt.eventually_ne hp
  have heq : (fun u => deriv (fun v => P a b c u v ^ (-3/2:ℝ)) 1)
      =ᶠ[nhds (1:ℝ)] (fun u => (b+u*c)*(-3/2:ℝ)*P a b c u 1 ^ (-5/2:ℝ)) := by
    filter_upwards [hp'] with u h
    have hv := ((derivV a b c u).rpow_const (p := -3/2) (Or.inl h)).deriv
    rw [show (-3/2:ℝ) - 1 = -5/2 by norm_num] at hv
    exact hv
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd := (((hasDerivAt_id' (1:ℝ)).mul_const c).const_add b).mul_const (-3/2:ℝ)
  have hr := hu.rpow_const (p := -5/2) (Or.inl hp)
  convert hd.mul hr using 1
  rw [Real.rpow_sub_one hp]
  field_simp
  ring

/-- The formula applies also when x or y is zero. It only requires
nonnegative U,V, as supplied by the original real integration domain. -/
theorem mixedDerivative (i j k x y U V : ℝ)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hU : 0 ≤ U) (hV : 0 ≤ V) :
    let K := i*j + k*(i*U+j*V)
    let H := k^2*U*V
    let D := (1+i*x)*(1+j*y) + k*(x*V*(1+j*y) + y*U*(1+i*x))
    HasDerivAt (fun u => deriv (fun v =>
      P (x*(i+k*V)) (y*(j+k*U)) (x*y*K) u v ^ (-3/2:ℝ)) 1)
      (x*y*(3/4)*D ^ (-5/2:ℝ) * (3*K + 5*H/D)) 1 := by
  intro K H D
  let a := x*(i+k*V)
  let b := y*(j+k*U)
  let c := x*y*K
  have hD : 0 < D := by unfold D; positivity
  have hp : P a b c 1 1 = D := by unfold a b c K D P; ring
  have hab : a*b-c = x*y*H := by unfold a b c K H; ring
  have hprod : (a+c)*(b+c) = c*D + x*y*H := by
    rw [← hab, ← hp]
    unfold P
    ring
  have h := bilinearDerivative a b c (hp.trans_ne hD.ne')
  rw [hp, mul_assoc 15, hprod] at h
  convert h using 1
  unfold c
  field_simp
  ring

#print axioms bilinearDerivative
#print axioms mixedDerivative

end MixedHeat
