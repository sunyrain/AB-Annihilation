import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From isolated pairs to the critical correction

The occupation-time split, the smoothing error, the variance and the PDE
identities are analytic inputs. The finite sums can have arbitrary size.
-/
namespace AB.Encounters

/-- The expected free occupation before a possible kill is a times its
probability. The expected occupation after a kill contributes G₀ per kill. -/
theorem survival (a G₀ G H : ℝ) (hp : 0 < a + G₀)
    (split : G = a*(1-H) + G₀*(1-H)) :
    H = 1 - G/(a+G₀) := by
  have h : G/(a+G₀) = 1-H := (div_eq_iff hp.ne').2 (by linarith only [split])
  linarith

theorem finite_rate (lam G H : ℝ) (hl : 0 < lam) (hg : 0 ≤ G)
    (h : H = 1 - G/(lam⁻¹ + G)) : lam*H = (lam⁻¹+G)⁻¹ := by
  have hp : 0 < lam⁻¹+G := by positivity
  rw [h]
  field_simp

/-- In the instantaneous model the Green equation at zero determines
the flux from all neighbours. D denotes the sum of the two diffusivities. -/
theorem instant_rate {ι : Type} (s : Finset ι) (G H : ι → ℝ)
    (D G₀ : ℝ) (hg : 0 < G₀)
    (green : D * ∑ i ∈ s, (G₀ - G i) = 1)
    (surv : ∀ i ∈ s, H i = 1 - G i/G₀) :
    D * ∑ i ∈ s, H i = G₀⁻¹ := by
  have h : ∑ i ∈ s, H i = (∑ i ∈ s, (G₀ - G i))/G₀ := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by
      rw [surv i hi, ← div_eq_mul_inv, sub_div, div_self hg.ne']
  rw [h, ← mul_div_assoc, green, one_div]

/-- On the exceptional set from (30), no third moment is required. -/
theorem exceptional_product (m n a b u : ℝ) (ha : 2*a ≤ u) (hb : 2*b ≤ u)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (bad : u < max m n) :
    m*n ≤ 4*((m-a)^2+(n-b)^2) := by
  rcases le_total n m with h|h
  · rw [max_eq_left h] at bad
    have hh : m*m ≤ (2*(m-a))^2 := by
      rw [← sq]
      exact pow_le_pow_left₀ hm (by linarith only [ha, bad]) 2
    linarith only [hh, mul_le_mul_of_nonneg_left h hm, sq_nonneg (n-b)]
  · rw [max_eq_right h] at bad
    have hh : n*n ≤ (2*(n-b))^2 := by
      rw [← sq]
      exact pow_le_pow_left₀ hn (by linarith only [hb, bad]) 2
    linarith only [hh, mul_le_mul_of_nonneg_right h hn, sq_nonneg (m-a)]

/-- The extra residents counted by the product, compared with an occupied
site indicator, are bounded by a factorial moment. -/
theorem stack (a : ℝ) (n : ℕ) (ha : 0 ≤ a) :
    0 ≤ a*n - (if 0 < n then a else 0) ∧
    a*n - (if 0 < n then a else 0) ≤ a*n*((n : ℝ)-1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [if_pos (Nat.succ_pos n), Nat.cast_succ]
    constructor
    · linarith only [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) n)]
    · linarith only [mul_nonneg ha (sq_nonneg (n : ℝ))]

/-- Dropping killing in the second half changes a positive test by at
most the late-kill probability times its maximum. -/
theorem kernel_error {ι : Type} (s : Finset ι) (p q f : ι → ℝ) (B e : ℝ)
    (hB : 0 ≤ B) (hp : ∀ i ∈ s, p i ≤ q i)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ B)
    (mass : (∑ i ∈ s, (q i - p i)) ≤ e) :
    0 ≤ ∑ i ∈ s, (q i - p i)*f i ∧ (∑ i ∈ s, (q i - p i)*f i) ≤ e*B := by
  constructor
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (sub_nonneg.mpr (hp i hi)) (hf i hi).1
  · calc
      _ ≤ ∑ i ∈ s, (q i - p i)*B := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hf i hi).2 (sub_nonneg.mpr (hp i hi))
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right mass hB

/-- Exponents of the four errors in Section 6.3 when h = t^a. -/
theorem power_balance (d : ℝ) (hd : 4 < d) :
    let a := 6/(d+2)
    let β := (d-4)/(d+2)
    0 < β ∧ β < 1 ∧ 0 < a ∧ a < 1 ∧ a-3 = -2-β ∧
    -(d/2)*a = -2-β ∧ -(d/2) ≤ -2-β ∧ -2+a*(1-d/2) ≤ -2-β := by
  dsimp
  have hp : 0 < d+2 := by linarith
  have a₁ : 6/(d+2) < 1 := by rw [div_lt_iff₀ hp]; linarith
  have h₁ : 6/(d+2)-3 = -2-(d-4)/(d+2) := by field_simp; ring
  have h₂ : -(d/2)*(6/(d+2)) = -2-(d-4)/(d+2) := by field_simp; ring
  refine ⟨div_pos (by linarith) hp, (div_lt_iff₀ hp).mpr (by linarith),
    div_pos (by norm_num) hp, a₁, h₁, h₂, ?_, ?_⟩
  · linarith only [h₂, mul_le_mul_of_nonneg_left a₁.le (show 0 ≤ d/2 by linarith)]
  · linarith only [h₂, a₁]

/-- Restarting the scalar barrier at arbitrarily small r yields its
limiting value. The hypothesis is the cross-multiplied comparison. -/
theorem restart (k t m n : ℝ) (hk : 0 < k) (ht : 0 < t)
    (h : ∀ r : ℝ, 0 < r → r < t → 2 ≤ k*(t + r*m)*n) :
    2/(k*t) ≤ n := by
  rw [div_le_iff₀ (by positivity : 0 < k*t)]
  by_contra! hn
  let r := min (t/2) ((2-n*(k*t))/(2*(1+|k*m*n|)))
  have denom : 0 < 2*(1+|k*m*n|) := by positivity
  have hr : 0 < r := lt_min (by positivity) (div_pos (by linarith) denom)
  have hb : r*(2*(1+|k*m*n|)) ≤ 2-n*(k*t) := (le_div_iff₀ denom).mp (min_le_right _ _)
  have hs : r < t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  linarith only [h r hr hs, hn, hb, hr,
    mul_le_mul_of_nonneg_left (le_abs_self (k*m*n)) hr.le]

/-- The factor (r/t)^2 dominates an initial mean of order 1/r. -/
theorem entrance (d t C : ℝ) (hd : 0 ≤ d) (ht : 0 < t) (hC : 0 ≤ C)
    (h : ∀ r : ℝ, 0 < r → r < t → d*t^2 ≤ C*r) : d = 0 := by
  by_contra ne
  have hp := lt_of_le_of_ne hd (Ne.symm ne)
  let r := min (t/2) (d*t^2/(C+1))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hs : r < t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have he : r*(C+1) ≤ d*t^2 := (le_div_iff₀ (by positivity : 0 < C+1)).mp (min_le_right _ _)
  linarith only [h r hr hs, hr, he]

/-- Critical correction and explicit remainder from (43)–(44).
    The second moment is the square of a norm. -/
theorem critical_correction (k V m m₂ c τ : ℝ) (hk : 0 < k) (hv : 0 < V)
    (h₀ : 0 ≤ m) (hsq : 0 ≤ m₂) (hz : m = 0 → m₂ = 0)
    (hn : m₂ ≤ 3*k^2*V^2/4)
    (identity : m = k*(V-m₂)/2) (amp : c = τ+m/2) :
    τ < c ∧ c ≤ τ+k*V/4 ∧ τ+k*V/4-c ≤ 3*k^3*V^2/16 := by
  have hm : 0 < m := by
    rcases h₀.eq_or_lt with h|h
    · linarith only [h, identity, congrArg (fun x => k*x) (hz h.symm), mul_pos hk hv]
    · exact h
  exact ⟨by linarith only [hm, amp],
         by linarith only [identity, amp, mul_nonneg hk.le hsq],
         by linarith only [identity, amp, mul_le_mul_of_nonneg_left hn hk.le]⟩

#print axioms survival
#print axioms finite_rate
#print axioms instant_rate
#print axioms exceptional_product
#print axioms stack
#print axioms kernel_error
#print axioms power_balance
#print axioms restart
#print axioms entrance
#print axioms critical_correction
end AB.Encounters
