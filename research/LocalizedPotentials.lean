import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Scalar components of Localized-Potentials.tex. The diffusion,
   independent replacements, compactness and limiting steps are analytic. -/
namespace LocalizedPotentials

theorem upper_gaussian {K d z : ℝ} (hd : 1 ≤ d) (hK : d ≤ K)
    (hz : 0 ≤ z) : 0 ≤ 2*(d-1) + (K-d)*z := by
  exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hd))
    (mul_nonneg (sub_nonneg.mpr hK) hz)

theorem lower_gaussian {K d z : ℝ} (hd : 1 ≤ d) (hK : d ≤ K)
    (hz : 0 ≤ z) : 1 ≤ 2*K+1-2*d+(d-1)*z := by
  linarith only [hK, mul_nonneg (sub_nonneg.mpr hd) hz]

theorem lower_scale {h u r c : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hh : h = c*r) :
    c*r*(h+u) ≤ h*(r+u) := by
  rw [hh]
  nlinarith only [mul_nonneg (mul_nonneg hc (sq_nonneg r)) (sub_nonneg.mpr hc')]

theorem tail_pair {R p : ℝ} (hp : 0 ≤ p) (hR : 1 ≤ R) (hb : R^40*p ≤ 1) :
    R^50 * R^4 * p^2 ≤ 1 := by
  calc
    _ = R^54 * p^2 := by ring
    _ ≤ R^80 * p^2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hR (by norm_num)) (sq_nonneg p)
    _ = (R^40*p)^2 := by ring
    _ ≤ 1 := by
      have h : 0 ≤ R^40*p := mul_nonneg (pow_nonneg (by linarith) _) hp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (add_nonneg h zero_le_one)]

theorem cluster_decay {K κ : ℝ} (hK : 1 ≤ K) (hκ : 100*K*κ = 1) (hk : 0 ≤ κ) :
    K*κ + 4*κ - 1 ≤ -(95:ℝ)/100 := by
  nlinarith only [hκ, mul_nonneg (sub_nonneg.mpr hK) hk]

theorem height_margin {K γ κ : ℝ} (hK : 1 ≤ K) (hκ : 100*K*κ = 1)
    (hk : 0 ≤ κ) (hγ : 4*K*γ = 1) : K*κ + 4*κ - 1 < -K*γ := by
  linarith only [cluster_decay hK hκ hk, hγ]

theorem active_box {q W : ℝ} (hw : 0 < W)
    (h : W/2 ≤ q*W+(1-q)*W/4) : 1/3 ≤ q := by
  apply le_of_mul_le_mul_right _ hw
  linarith only [h]

theorem hit_gain {δ c W C : ℝ} (h : 2*C*δ ≤ c*W/16) :
    c*W/16 ≤ c*W/8-C*(2*δ) := by
  linarith only [h]

theorem retained_deficit {m H d : ℝ} (hd : 2*H < d) : m-d+2*H < m := by
  linarith only [hd]

theorem decay_interpolation {p : ℝ} (θ : ℝ)
    (he : (p-1)*θ=1) : θ*p/2+(1-θ)/2=1 := by
  linarith only [he]

theorem interval_product (K P F : ℝ) :
    (F-P)*(F-K*P) = F^2+K*P^2-(K+1)*P*F := by
  ring

theorem error_expansion (K P G e : ℝ) :
    (G+e-P)*(G+e-K*P) = (G-P)*(G-K*P)+(2*G-(K+1)*P)*e+e^2 := by
  ring

theorem interior_margin {x y z : ℝ} (hx : x ≤ z) (hy : z ≤ y) :
    (z-x)*(z-y) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) (sub_nonpos.mpr hy)

theorem no_loss {K p f : ℝ} (hK : 1 ≤ K) (hp : 0 ≤ p)
    (hf : 0 ≤ f) (closed : f + K*p ≤ 0) : p = 0 ∧ f = 0 := by
  have h := mul_nonneg (sub_nonneg.mpr hK) hp
  constructor <;> linarith

theorem rigidity_criterion {p f K : ℝ}
    (h : (f-p)*(f-K*p) ≤ 0) : (p ≤ f ∧ f ≤ K*p) ∨ (K*p ≤ f ∧ f ≤ p) := by
  rcases le_total p f with hp | hp
  · rcases le_total f (K*p) with h' | h'
    · exact Or.inl ⟨hp, h'⟩
    rcases hp.eq_or_lt with he | hlt
    · exact Or.inr ⟨h', he.ge⟩
    rcases h'.eq_or_lt with he | hlt'
    · exact Or.inl ⟨hp, he.ge⟩
    exact (not_lt.mpr h (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hlt'))).elim
  · rcases le_total (K*p) f with h' | h'
    · exact Or.inr ⟨h', hp⟩
    rcases hp.eq_or_lt with he | hlt
    · exact Or.inl ⟨he.ge, h'⟩
    rcases h'.eq_or_lt with he | hlt'
    · exact Or.inr ⟨he.ge, hp⟩
    exact (not_lt.mpr h (mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr hlt'))).elim

#print axioms upper_gaussian
#print axioms lower_gaussian
#print axioms lower_scale
#print axioms tail_pair
#print axioms cluster_decay
#print axioms height_margin
#print axioms active_box
#print axioms hit_gain
#print axioms retained_deficit
#print axioms decay_interpolation
#print axioms interval_product
#print axioms error_expansion
#print axioms interior_margin
#print axioms no_loss
#print axioms rigidity_criterion

end LocalizedPotentials
