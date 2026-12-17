import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Algebra for the two critical entrance energies. The PDE, spectral
estimates, integration to time zero and finiteness of the supremum are inputs. -/
namespace AB.Entrance

section Algebra
variable {R : Type*} [CommRing R]

/-- With P = A - B and gap = d_f - d_s the two bulk terms agree. -/
theorem mirror (d gap p b : R) :
    (d+gap)*p^2 + 2*gap*p*b + gap*b^2 = d*p^2 + gap*(p+b)^2 := by ring

/-- Clear c e (c+e) in the sum of the two quotient energies. -/
theorem weightedGap (a b c e : R) :
    (e*a^2+c*b^2)*(c+e)-c*e*(a-b)^2 = (e*a+c*b)^2 := by ring

theorem quotientLoss (u v h : R) :
    u^2-2*h*u*v+h^2*v^2 = (u-h*v)^2 := by ring

theorem reaction (c e star h p : R) :
    2*h*(-(c+e)*(c*h)+c*p)+star*c*h^2 =
    -2*(c*h)^2-(2*e-star)*c*h^2+2*(c*h)*p := by ring

theorem mirrorReaction (c e star h p : R) :
    2*h*(-(c+e)*(e*h)-e*p)+star*e*h^2 =
    -2*(e*h)^2-(2*c-star)*e*h^2-2*(e*h)*p := by ring

end Algebra

/-- The elementary bound from 1-exp(-x) ≤ x integrates to p^4/96.
At p=4/3 its coefficient, including 1/16, is 1/486. -/
theorem crudeFactor : (4/3 : ℝ)^4 / 96 / 16 = 1/486 := by ring

/-- Primitive of (4/3-2x)(x-x²/2+x³/6)² with zero constant term. -/
noncomputable def budget (x : ℝ) : ℝ :=
  4*x^3/9 - 5*x^4/6 + 5*x^5/9 - 25*x^6/108 + 10*x^7/189 - x^8/144

theorem budgetValue : budget (2/3) - budget 0 = 9400/413343 := by
  norm_num [budget]

/-- z = K δ²/(π² d_s³), J = actual band integral, b = 0.
The cubic comparison and the PDE hypotheses are external to this lemma. -/
theorem improvedFactor {z J : ℝ} (hz : 0 ≤ z)
    (hz' : z < 275562/1175) (hJ : J ≤ budget (2/3) - budget 0) :
    z * J / 16 < 4/3 - 1 := by
  rw [budgetValue] at hJ
  linarith [mul_le_mul_of_nonneg_left hJ hz]

/-- S bounds all u E(u). The last hypothesis comes from integrating
the weighted differential inequality and taking the supremum. -/
theorem contraction {S p b η : ℝ} (hs : 0 ≤ S) (hgap : b + η < p - 1)
    (hint : (p - 1) * S ≤ (b + η) * S) : S = 0 := by
  by_contra hn
  exact (not_lt_of_ge hint) (mul_lt_mul_of_pos_right hgap (lt_of_le_of_ne hs (Ne.symm hn)))


/-- A one-parameter Young inequality, before division by θ(1-θ). -/
theorem timeSplit {early late θ : ℝ} :
    θ * (1-θ) * (early + late)^2 ≤ θ * early^2 + (1-θ) * late^2 := by
  nlinarith [sq_nonneg (θ * early - (1-θ) * late)]

/-- Primitive for one frequency ω. The factor 1/d_s is left outside. -/
theorem multiplierArea {ω p t : ℝ} (h : 2 * t * ω = p) :
    p * t * ω - (t * ω)^2 = p^2 / 4 := by
  rw [← h]
  ring

/-- ∫ x²(p-2x) dx on the interval [0,p/2]. -/
theorem bandArea (p : ℝ) :
    p * (p/2)^3 / 3 - (p/2)^4 / 2 = p^4 / 96 := by ring

/-- U = integral of the early band energy, W = late band energy.
Q is the available weighted square loss. -/
theorem absorb {U W Q I θ : ℝ} (hθ : 0 < θ)
    (hs : I ≤ U / (1-θ) + W / θ) (hl : W ≤ θ * Q) :
    I - Q ≤ U / (1-θ) := by
  have h : W / θ ≤ Q := (div_le_iff₀ hθ).mpr (by rwa [mul_comm])
  linarith

/-- The choice p = 4/3 and λ = 1/8 gives a short exact example. -/
theorem splitExample :
    (4/3 : ℝ)^2 * 3 / 8 = 2/3 ∧
    (4/3 : ℝ)^4 * (1/8)^2 / (1536 * (1-2/3)) = (4/3-1)/3456 := by
  norm_num

/-- A longer late interval. λ = (9/10)^64, p = 65/64. -/
theorem splitConstants :
    ((10/9:ℝ) - 1) / (65/64 - 1) = 64/9 ∧
    (65/64:ℝ)^2 * (64/9) / 8 = 4225/4608 ∧
    (4225/4608:ℝ) < 1 ∧
    (9/10:ℝ)^64 < 1/848 := by
  norm_num

/-- The analytic input must bound the two terms with these very weights. -/
theorem splitThreshold {z : ℝ} (hz : z ≤ 1300000) :
    z * ((65/64:ℝ)^4 * (1/848)^2 / (1536 * (1 - 4225/4608))) < 65/64 - 1 := by
  have ha : 0 < (65/64:ℝ)^4 * (1/848)^2 / (1536 * (1 - 4225/4608)) := by norm_num
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hz ha.le)
  norm_num

end AB.Entrance

#print axioms AB.Entrance.mirror
#print axioms AB.Entrance.weightedGap
#print axioms AB.Entrance.quotientLoss
#print axioms AB.Entrance.reaction
#print axioms AB.Entrance.mirrorReaction
#print axioms AB.Entrance.crudeFactor
#print axioms AB.Entrance.budgetValue
#print axioms AB.Entrance.improvedFactor
#print axioms AB.Entrance.contraction
#print axioms AB.Entrance.timeSplit
#print axioms AB.Entrance.multiplierArea
#print axioms AB.Entrance.bandArea
#print axioms AB.Entrance.absorb
#print axioms AB.Entrance.splitExample
#print axioms AB.Entrance.splitConstants
#print axioms AB.Entrance.splitThreshold
