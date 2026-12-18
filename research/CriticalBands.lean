import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Scalar parts of Critical-Bands.tex. Densities are in units 1/(kt).
   Neither the parabolic estimates nor the sizes of the model constants
   are asserted by these lemmas. -/
namespace CriticalBands

/-- Pointwise cross reaction, allowing either population to vanish. -/
theorem cross_reaction {a₁ a₂ b₁ b₂ ℓ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (h₁ : ℓ ≤ a₁ + b₁) (h₂ : ℓ ≤ a₂ + b₂) :
    ((a₁ + a₂) / 2) * (ℓ - (a₁ + a₂) / 2) ≤
      (a₁ * b₂ + a₂ * b₁) / 2 := by
  nlinarith only [mul_le_mul_of_nonneg_left h₁ ha₂,
    mul_le_mul_of_nonneg_left h₂ ha₁, sq_nonneg (a₁ - a₂)]

/-- The residual in (5), multiplied by g to avoid any inverse moment.
    D may be the positive part of threshold minus the smaller total. -/
theorem moving_denominator {a₁ a₂ b₁ b₂ ℓ p q r threshold D : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (h₁ : ℓ ≤ a₁ + b₁) (h₂ : ℓ ≤ a₂ + b₂)
    (hq : 0 ≤ q) (hp : p + 2*q ≤ threshold)
    (hr : 1 + r*q ≤ threshold) (hD : 0 ≤ D) (hd : threshold - ℓ ≤ D) :
    let g := (a₁ + a₂) / 2 + q
    (p + 2*q) * g + q + r*q^2 + (a₁*b₁ + a₂*b₂) / 2 -
      (b₁ + b₂) * g - g^2 ≤ 2*D*g := by
  let c := (a₁+a₂) / 2
  let g := c+q
  have hc : 0 ≤ c := by unfold c; linarith
  have hg : 0 ≤ g := add_nonneg hc hq
  have hb : 2*(ℓ-c) ≤ b₁+b₂ := by unfold c; linarith
  have hcross : (g+q)*(ℓ-c) ≤ (b₁+b₂)*g - (a₁*b₁+a₂*b₂)/2 := by
    have h := cross_reaction ha₁ ha₂ h₁ h₂
    have hq' := mul_le_mul_of_nonneg_left hb hq
    unfold g c at *
    linarith
  have hpg := mul_le_mul_of_nonneg_left (show p+2*q-ℓ ≤ D by linarith) hg
  have hrq := mul_le_mul_of_nonneg_left (show 1+r*q-ℓ ≤ D by linarith) hq
  have hdc := mul_nonneg hD hc
  dsimp only
  unfold g c at *
  linarith [sq_nonneg q]

/-- Both estimates after the dyadic and heat integrations, at the bounds (T). -/
theorem density_contraction (R S : ℝ) (hR : 0 ≤ R)
    (hstrip : R ≤ (32/7) * (S + (1/1875) * R))
    (hsplit : S ≤ (8/165 + 189/1250) * R) :
    R = 0 := by
  have h : R ≤ (44048/48125)*R := by linarith
  linarith

/-- A sufficient scalar test for the unshifted energy on page 4. -/
theorem unshifted_contraction (S b z cut I : ℝ) (hS : 0 ≤ S)
    (hb : b ≤ 1/5000) (hz₀ : 0 ≤ z) (hz : z ≤ 300000000)
    (hc₀ : 0 ≤ cut) (hc : cut ≤ 613/10000000)
    (hi : I ≤ 6/1000)
    (hsplit : S ≤ 160*(b+z*cut^2*I/(16*(1-93/100)))*S) :
    S = 0 := by
  have hsq : cut^2 ≤ (613/10000000 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hc₀]
  have hu := mul_le_mul_of_nonneg_left hi (mul_nonneg hz₀ (sq_nonneg cut))
  have hv := mul_le_mul_of_nonneg_left hsq hz₀
  have h : 160*(b+z*cut^2*I/(16*(1-93/100))) ≤ (999/1000:ℝ) := by
    norm_num
    linarith only [hu, hv, hb, hz]
  linarith [mul_le_mul_of_nonneg_right h hS]

/-- A pointwise bound for the smaller offset on page 13. Inputs are in units 1/t. -/
theorem strong_residual {g cross r : ℝ}
    (hg : 98/100 ≤ g) (hc : (98/100)*g ≤ cross) (hr : r ≤ 250) :
    (161/160 + 2/1000)*g + 1/1000 + r/1000000 -
      cross - 2*(1 - 98/100)*g^2 ≤ 0 := by
  have h : (98/100)*g ≤ g^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hg (show 0 ≤ g by linarith)]
  linarith

/-- On the exceptional set use only positivity and the offset. -/
theorem exceptional_residual {g cross r : ℝ}
    (hg : 1/1000 ≤ g) (hc : 0 ≤ cross) (hr : r ≤ 250) :
    (161/160 + 2/1000)*g + 1/1000 + r/1000000 -
      cross - 2*(1 - 98/100)*g^2 ≤ 3*g := by
  linarith [sq_nonneg g]

/-- A dyadic strip and weighted split yield zero once the bounds on page 13 hold. -/
theorem explicit_contraction (R S : ℝ) (hR : 0 ≤ R)
    (hstrip : R ≤ (2/(98/100)+1/(2*(998/1000))) *
      (S + 3000/10^14 * R))
    (hsplit : S ≤ (6000/10^14/(4/1000) +
      75000000*(613/10^7)^2*(6/1000)/(16*(1/160)*(1-(933/1000)/(98/100)))) * R) :
    R = 0 := by
  have h : R ≤ (9/10)*R := by linarith
  linarith

end CriticalBands

#print axioms CriticalBands.cross_reaction
#print axioms CriticalBands.moving_denominator
#print axioms CriticalBands.density_contraction
#print axioms CriticalBands.unshifted_contraction
#print axioms CriticalBands.strong_residual
#print axioms CriticalBands.exceptional_residual
#print axioms CriticalBands.explicit_contraction
