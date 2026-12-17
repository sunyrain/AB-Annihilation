import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Extracting a common response from nonunique families

The finite differences in (R7) only require finitely many contrasts.
The bounds can be applied to evaluations by linear tests. The probabilistic
coupling, analytic bounds and integrability of the heat kernels are inputs.
-/

namespace AB.Response

/-- The n-th forward difference with step h at x. -/
def diff (h : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x
  | n+1, x => diff h f n (x+h) - diff h f n x

theorem linear (h : ℝ) (f g : ℝ → ℝ) (a : ℝ) (n : ℕ) (x : ℝ) :
    diff h (fun t => a*f t + g t) n x = a * diff h f n x + diff h g n x := by
  induction n generalizing x with
  | zero => simp [diff]
  | succ n ih =>
    rw [diff, ih, ih, diff, diff]
    ring

/-- A Leibniz identity with a linear factor. -/
theorem mul_coord (h : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    diff h (fun t => t*f t) (n+1) x =
      x * diff h f (n+1) x + ((n:ℝ)+1)*h*diff h f n (x+h) := by
  induction n generalizing x with
  | zero => simp only [diff, Nat.cast_zero]; ring
  | succ n ih =>
    rw [diff, ih, ih, Nat.cast_succ]
    simp only [diff]
    ring

theorem top_power (h : ℝ) (n : ℕ) (x : ℝ) :
    diff h (fun t => t^n) n x = (n.factorial:ℝ) * h^n := by
  induction n generalizing x with
  | zero => simp [diff]
  | succ n ih =>
    simp_rw [pow_succ']
    rw [mul_coord, diff, ih, ih, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    ring

theorem lower_power (h : ℝ) (i n : ℕ) (hi : i < n) (x : ℝ) :
    diff h (fun t => t^i) n x = 0 := by
  induction n generalizing x with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    rw [diff]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
    · rw [ih lt, ih lt, sub_self]
    · subst i
      rw [top_power, top_power, sub_self]

private theorem lower_sum (h : ℝ) (a : ℕ → ℝ) (m n : ℕ) (hm : m ≤ n) (x : ℝ) :
    diff h (fun t => ∑ i ∈ Finset.range m, a i * t^i) n x = 0 := by
  induction m with
  | zero =>
    have zero : ∀ k y, diff h (fun _ => 0) k y = 0 := by
      intro k
      induction k with
      | zero => simp [diff]
      | succ k ih => simp only [diff, ih, sub_zero, implies_true]
    simpa using zero n x
  | succ m ih =>
    have ha : (fun t : ℝ => ∑ i ∈ Finset.range (m+1), a i * t^i) =
        fun t => a m * t^m + ∑ i ∈ Finset.range m, a i * t^i := by
      funext t
      rw [Finset.sum_range_succ, add_comm]
    rw [ha, linear, lower_power h m n hm, ih (Nat.le_of_succ_le hm), mul_zero, zero_add]

/-- All terms below order n vanish, at every step and base point. -/
theorem extract (h : ℝ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    diff h (fun t => ∑ i ∈ Finset.range (n+1), a i * t^i) n x =
      a n * ((n.factorial:ℝ)*h^n) := by
  have ha : (fun t : ℝ => ∑ i ∈ Finset.range (n+1), a i * t^i) =
      fun t => a n * t^n + ∑ i ∈ Finset.range n, a i * t^i := by
    funext t
    rw [Finset.sum_range_succ, add_comm]
  rw [ha, linear, top_power, lower_sum h a n n le_rfl, add_zero]

/-- No regularity in the contrast is assumed between the sampled points. -/
theorem stability (h : ℝ) (f g : ℝ → ℝ) (n : ℕ) (x ε : ℝ)
    (data : ∀ i : ℕ, i ≤ n → |f (x+i*h) - g (x+i*h)| ≤ ε) :
    |diff h f n x - diff h g n x| ≤ 2^n * ε := by
  induction n generalizing x with
  | zero => simpa [diff] using data 0 le_rfl
  | succ n ih =>
    have left := ih x (fun i hi => data i (Nat.le.step hi))
    have right := ih (x+h) (by
      intro i hi
      have hi' := data (i+1) (Nat.succ_le_succ hi)
      rwa [Nat.cast_succ, show x+((i:ℝ)+1)*h = x+h+i*h by ring] at hi')
    rw [diff, diff, show diff h f n (x+h) - diff h f n x -
        (diff h g n (x+h) - diff h g n x) =
        (diff h f n (x+h) - diff h g n (x+h)) - (diff h f n x - diff h g n x) by ring]
    refine (abs_sub _ _).trans ?_
    rw [pow_succ]
    linarith only [left, right]

theorem divided (h : ℝ) (a : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) (ε : ℝ)
    (hp : 0 < h)
    (data : ∀ i : ℕ, i ≤ n →
      |f (i*h) - ∑ j ∈ Finset.range (n+1), a j * (i*h)^j| ≤ ε) :
    |diff h f n 0 / ((n.factorial:ℝ)*h^n) - a n| ≤
      2^n * ε / ((n.factorial:ℝ)*h^n) := by
  have hn : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hden := mul_pos hn (pow_pos hp n)
  have bound := stability h f (fun t => ∑ j ∈ Finset.range (n+1), a j * t^j)
    n 0 ε (by simpa only [zero_add] using data)
  rw [extract] at bound
  rw [div_sub' hden.ne', abs_div, abs_of_pos hden, mul_comm _ (a n)]
  exact div_le_div_of_nonneg_right bound hden.le

/-- The early cutoff gives at least j powers of the contrast for every i < j. -/
theorem cutoff (i j : ℕ) (lt : i < j) :
    (j:ℝ) ≤ (i:ℝ) + ((j:ℝ)+1)^2/((i:ℝ)+1) := by
  have le : (i:ℝ) ≤ j := by exact_mod_cast lt.le
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < (i:ℝ)+1)]
  nlinarith [mul_nonneg (show 0 ≤ (j:ℝ) by positivity) (sub_nonneg.mpr le)]

#print axioms linear
#print axioms mul_coord
#print axioms top_power
#print axioms lower_power
#print axioms extract
#print axioms stability
#print axioms divided
#print axioms cutoff
end AB.Response
