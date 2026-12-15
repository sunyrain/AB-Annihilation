import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-!
# The algebra behind the density and segregation estimates

The input of the stochastic part is the conditional bound (5).
After expectation the geometric lemma is applied to a sequence of
rescaled densities on successive time intervals.
-/
namespace AB.Order

theorem comparison (m n H : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n) (hH : 0 < H) :
    min m (n-H) ≤ 2*m*n/(m+n+H) := by
  apply (le_div_iff₀ (by positivity : 0 < m+n+H)).2
  rcases le_total m (n-H) with he | he
  · rw [min_eq_left he]
    nlinarith [mul_le_mul_of_nonneg_left he hm]
  · rw [min_eq_right he]
    nlinarith [mul_nonneg (by linarith : 0 ≤ n+H) (by linarith : 0 ≤ m-n+H)]

theorem one_sided (m n H : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n) (hH : 0 < H) :
    m - max (m-n+H) 0 ≤ 2*m*n/(m+n+H) := by
  apply le_trans _ (comparison m n H hm hn hH)
  apply le_min
  · linarith [le_max_right (m-n+H) (0 : ℝ)]
  · linarith [le_max_left (m-n+H) (0 : ℝ)]

theorem minority (m n H : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n) (hH : 0 < H) :
    min m n ≤ 2*m*n/(m+n+H) + H := by
  apply sub_le_iff_le_add.mp
  apply le_trans _ (comparison m n H hm hn hH)
  exact le_min (by linarith [min_le_left m n]) (by linarith [min_le_right m n])

/-- A uniform bound on the rescaled densities along geometric times.
    Use a=q*b^α and u(n)=(b^n*t)^α ρ(b^n*t). -/
theorem iteration (u : ℕ → ℝ) (a C : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (step : ∀ n, u (n+1) ≤ a * u n + C) :
    ∀ n, u n ≤ max (u 0) (C / (1-a)) := by
  let M := max (u 0) (C / (1-a))
  have hcap : C ≤ M * (1-a) :=
    (div_le_iff₀ (by linarith : 0 < 1-a)).mp (le_max_right _ _)
  intro n
  change u n ≤ M
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih => linarith only [step n, hcap, mul_le_mul_of_nonneg_left ih ha]

#print axioms comparison
#print axioms one_sided
#print axioms minority
#print axioms iteration
end AB.Order
