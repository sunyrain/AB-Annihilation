import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The weighted contact inequality

The edges may have weight zero. Only positive contacts need a dead endpoint.
All finite sets are arbitrary. We use the sum over *all* labels to bound
the second moment, even though only dead labels enter the first estimate.
-/

noncomputable section
namespace AB.Contact

variable {E V : Type} [DecidableEq V]

/-- Total weight of contacts incident with one label. -/
def degree (s : Finset E) (l r : E → V) (w : E → ℝ) (v : V) : ℝ :=
  ∑ e ∈ s, if l e = v ∨ r e = v then w e else 0

theorem count_contacts (s : Finset E) (dead : Finset V)
    (l r : E → V) (w : E → ℝ) (hw : ∀ e ∈ s, 0 ≤ w e)
    (cover : ∀ e ∈ s, 0 < w e → l e ∈ dead ∨ r e ∈ dead) :
    ∑ e ∈ s, w e ≤ ∑ v ∈ dead, degree s l r w v := by
  unfold degree
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e he
  have hn (v : V) (_ : v ∈ dead) :
      0 ≤ if l e = v ∨ r e = v then w e else 0 := by
    split
    · exact hw e he
    · exact le_rfl
  rcases (hw e he).eq_or_lt with hz | hp
  · exact hz.symm.le.trans (Finset.sum_nonneg hn)
  rcases cover e he hp with h | h
  · simpa only [eq_self, true_or, if_true] using Finset.single_le_sum hn h
  · simpa only [eq_self, or_true, if_true] using Finset.single_le_sum hn h

/-- W² ≤ D times the sum of squared weighted degrees. -/
theorem weighted_cover (s : Finset E) (dead labels : Finset V)
    (hd : dead ⊆ labels) (l r : E → V) (w : E → ℝ) (hw : ∀ e ∈ s, 0 ≤ w e)
    (cover : ∀ e ∈ s, 0 < w e → l e ∈ dead ∨ r e ∈ dead) :
    (∑ e ∈ s, w e)^2 ≤ (dead.card : ℝ) * ∑ v ∈ labels, (degree s l r w v)^2 := by
  let d := degree s l r w
  calc
    _ ≤ (∑ v ∈ dead, d v)^2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg hw) (count_contacts s dead l r w hw cover) 2
    _ ≤ (dead.card : ℝ) * ∑ v ∈ dead, (d v)^2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq dead (fun _ => (1 : ℝ)) d
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => sq_nonneg _)

/-- A common positive linear expectation preserves all linear inequalities
on the three observables D (deaths), W (total weight), S (sum of squared
degrees). We need no assumption on moments of any other observables.
For conditional laws this property is used at a fixed starting configuration. -/
def PositiveMeans {Ω : Type} (D W S : Ω → ℝ) (d w s : ℝ) : Prop :=
  ∀ a b c : ℝ, (∀ ω, 0 ≤ a*D ω + b*W ω + c*S ω) → 0 ≤ a*d + b*w + c*s

/-- Pass W² ≤ D S to (E W)² ≤ (E D) (E S) using positivity and linearity only. -/
theorem mean_cauchy {Ω : Type} (D W S : Ω → ℝ) (d w s : ℝ)
    (hD : ∀ ω, 0 ≤ D ω) (hS : ∀ ω, 0 ≤ S ω)
    (hcov : ∀ ω, W ω ^ 2 ≤ D ω * S ω) (hm : PositiveMeans D W S d w s) :
    w^2 ≤ d*s := by
  have hd : 0 ≤ d := by simpa using hm 1 0 0 (by simpa using hD)
  have hs : 0 ≤ s := by simpa using hm 0 0 1 (by simpa using hS)
  have hq (a b : ℝ) : 0 ≤ a^2*d + 2*a*b*w + b^2*s := by
    apply hm
    intro ω
    have ha := mul_nonneg (sq_nonneg a) (hD ω)
    have hb := mul_nonneg (sq_nonneg b) (hS ω)
    have hsq := mul_le_mul_of_nonneg_left (hcov ω) (sq_nonneg (2*a*b))
    have he : (-(2*a*b*W ω))^2 ≤ (a^2*D ω + b^2*S ω)^2 := by
      linarith only [hsq, sq_nonneg (a^2*D ω - b^2*S ω)]
    have hle := le_of_sq_le_sq he (add_nonneg ha hb)
    linarith only [hle]
  rcases hs.eq_or_lt with h | h
  · subst s
    have hq' := hq w (-(d+1))
    linarith only [hq', mul_nonneg hd (sq_nonneg w), sq_nonneg w]
  · apply le_of_mul_le_mul_left _ h
    linarith only [hq s (-w)]

/-- One side of the bipartite degree sum. Take p i j k = E[wᵢⱼ wᵢₖ].
Apply also with the species interchanged. -/
theorem degree_second {I J : Type} (A : Finset I) (B : Finset J)
    (p : I → J → J → ℝ) (C h G : ℝ) (hC : 0 ≤ C)
    (diagonal : ∀ i ∈ A, ∀ j ∈ B, p i j j ≤ C*h*G)
    (off_diagonal : ∀ i ∈ A, ∀ j ∈ B, ∀ k ∈ B, j ≠ k → p i j k ≤ C*h^2) :
    (∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ B, p i j k) ≤
      (A.card : ℝ)*B.card*C*h*(G+B.card*h) := by
  classical
  calc
    _ ≤ ∑ _i ∈ A, ∑ _j ∈ B, (C*h*G + B.card*(C*h^2)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ ≤ ∑ k ∈ B, ((if j = k then C*h*G else 0) + C*h^2) := by
          apply Finset.sum_le_sum
          intro k hk
          by_cases he : j = k
          · subst k
            rw [if_pos rfl]
            exact (diagonal i hi j hj).trans (le_add_of_nonneg_right (by positivity))
          · rw [if_neg he, zero_add]
            exact off_diagonal i hi j hj k hk he
        _ = _ := by
          rw [Finset.sum_add_distrib]
          simp [hj]
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

/-- The two contact moment estimates imply the meeting lemma. The input
G may include the clock term 1/λ. The case of an empty species is included. -/
theorem density_loss (m n h G c C d w s : ℝ)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hh : 0 < h) (hG : 0 < G)
    (hc : 0 < c) (hC : 0 < C) (hd : 0 ≤ d)
    (first : c*m*n*h ≤ w)
    (second : s ≤ C*m*n*h*(G+(m+n)*h))
    (cs : w^2 ≤ d*s) :
    (c^2/C) * (m*n)/(m+n+G/h) ≤ d := by
  rcases (mul_nonneg hm hn).eq_or_lt with hz | hp
  · rw [← hz, mul_zero, zero_div]
    exact hd
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ c*m*n*h) first 2
  have h2 := cs.trans (mul_le_mul_of_nonneg_left second hd)
  have h3 : c^2*(m*n) ≤ d*C*(G/h+m+n) := by
    apply le_of_mul_le_mul_left _ (mul_pos hp (pow_pos hh 2))
    have he : (m*n*h^2)*(d*C*(G/h+m+n)) = d*(C*m*n*h*(G+(m+n)*h)) := by
      field_simp
      ring
    rw [he]
    linarith only [h1,h2]
  rw [div_le_iff₀ (by positivity : 0 < m+n+G/h), div_mul_eq_mul_div, div_le_iff₀ hC]
  linarith only [h3]

#print axioms count_contacts
#print axioms weighted_cover
#print axioms mean_cauchy
#print axioms degree_second
#print axioms density_loss

end AB.Contact
