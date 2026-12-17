import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted Hermite projections at the conditioning point

The recursions for b(j) = binom(2j,j)/4^j are inputs. The proofs below
are finite-dimensional and do not assume that one may condition an
arbitrary mean-square convergent series at an individual point.
-/

namespace AB.Slice

/-- The two finite telescoping identities used at zero and at degree 2047. -/
theorem central_sums (b : ℕ → ℝ) (base : b 0 = 1)
    (step : ∀ n : ℕ, (2*(n:ℝ)+2)*b (n+1) = (2*(n:ℝ)+1)*b n) (N : ℕ) :
    (∑ j ∈ Finset.range N, b j/(2*(j:ℝ)+2)) = 1-b N ∧
    (∑ j ∈ Finset.range N, b j) = 2*(N:ℝ)*b N := by
  induction N with
  | zero => simp [base]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih.1, ih.2, Nat.cast_succ]
    have aux : b n/(2*(n:ℝ)+2) = b n - b (n+1) := by
      rw [div_eq_iff (by positivity : 2*(n:ℝ)+2 ≠ 0)]
      linarith only [step n]
    rw [aux]
    constructor <;> linarith only [step n]

/-- For each fixed perpendicular degree k ≥ 2 the weights sum to at most one. -/
theorem slice_weights (b : ℕ → ℝ) (base : b 0 = 1) (pos : ∀ n, 0 ≤ b n)
    (step : ∀ n : ℕ, (2*(n:ℝ)+2)*b (n+1) = (2*(n:ℝ)+1)*b n)
    (k : ℝ) (hk : 2 ≤ k) (N : ℕ) :
    (∑ j ∈ Finset.range N, b j/(2*(j:ℝ)+k)) ≤ 1 := by
  calc
    _ ≤ ∑ j ∈ Finset.range N, b j/(2*(j:ℝ)+2) := by
      exact Finset.sum_le_sum fun j _ =>
        div_le_div_of_nonneg_left (pos j) (by positivity) (by linarith only [hk])
    _ = 1-b N := (central_sums b base step N).1
    _ ≤ 1 := sub_le_self _ (pos N)

/-- Weighted Cauchy for a single group. x may be the norms of the
components after projection onto a fixed perpendicular degree. -/
theorem weighted {ι : Type} (s : Finset ι) (a w x : ι → ℝ) (C : ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hc : (∑ i ∈ s, a i^2/w i) ≤ C) :
    (∑ i ∈ s, a i*x i)^2 ≤ C * ∑ i ∈ s, w i*x i^2 := by
  have hx (i : ι) (hi : i ∈ s) : 0 ≤ w i*x i^2 :=
    mul_nonneg (hw i hi).le (sq_nonneg _)
  refine le_trans (Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (f := fun i => a i^2/w i) (g := fun i => w i*x i^2)
    (fun i hi => div_nonneg (sq_nonneg _) (hw i hi).le) hx ?_)
    (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg hx))
  intro i hi
  rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (hw i hi).ne']

/-- Orthogonal k-components can be summed after one direction has been
removed. C=1 for the conditional slice, and C is the maximal leakage
weight in the sign-transfer estimate. -/
theorem residual {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (a x : κ → ι → ℝ) (w v r : ι → ℝ) (L : κ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ i ∈ s, 0 < w i)
    (hc : ∀ k ∈ t, (∑ i ∈ s, (a k i)^2/w i) ≤ C)
    (loss : ∀ k ∈ t, L k ≤ (∑ i ∈ s, a k i*x k i)^2)
    (budget : ∀ i ∈ s, (∑ k ∈ t, x k i^2) ≤ v i-r i^2) :
    (∑ k ∈ t, L k) ≤ C * ∑ i ∈ s, w i*(v i-r i^2) := by
  calc
    _ ≤ ∑ k ∈ t, C * ∑ i ∈ s, w i*x k i^2 := by
      exact Finset.sum_le_sum fun k hk =>
        (loss k hk).trans (weighted s (a k) w (x k) C hw (hc k hk))
    _ = C * ∑ i ∈ s, w i * ∑ k ∈ t, x k i^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (budget i hi) (hw i hi).le) hC

/-- The gain from a fixed trial and its exact deficit from the full
conditional contribution. Eqs. (53) and (54) use just the fixed gain. -/
theorem test_gain (A G YZ Z₂ residual₂ : ℝ) (h : G = YZ-Z₂/2)
    (hr : residual₂ = 2*A-2*YZ+Z₂) (hn : 0 ≤ residual₂) :
    G ≤ A ∧ A - G = residual₂/2 := by
  constructor <;> linarith only [h, hr, hn]

theorem fixed_test (p J M H w v G Z₂ : ℝ)
    (pl : 3.14159 ≤ p) (pu : p ≤ 3.14160)
    (hj : 0.83768 ≤ J) (hm : 0.589 ≤ M) (hw : w ≤ 11.578)
    (hh : 0.1628 ≤ H) (hv : v ≤ 9.317)
    (hg : p*G = 2*0.8376*J-0.8376^2+6*0.0254*M-6*0.0254^2*w
      +10*0.0087*H-10*0.0087^2*v)
    (hz : p*Z₂ = 2*(0.8376^2+6*0.0254^2*w+10*0.0087^2*v)) :
    0.2399 < G ∧ Z₂ < 0.693^2 := by
  have hp : 0 < p := by linarith only [pl]
  exact ⟨lt_of_mul_lt_mul_left (by linarith only [pu, hj, hm, hw, hh, hv, hg]) hp.le,
    lt_of_mul_lt_mul_left (by linarith only [pl, hw, hv, hz]) hp.le⟩

/-- The portion of a vector which is orthogonal to the slice functional
    has exactly this squared norm. Take v_n = √(2n+2)t_n and
    b_n = h_(2n)(0) / √(2n+2) in Appendix B.4. -/
theorem projection_loss {ι : Type} (s : Finset ι) (v b : ι → ℝ) (w m : ℝ)
    (hp : 0 < w) (hw : ∑ i ∈ s, (b i)^2 = w) (hm : ∑ i ∈ s, v i*b i = m) :
    (∑ i ∈ s, (v i-m/w*b i)*b i) = 0 ∧
    (∑ i ∈ s, (v i-m/w*b i)^2) = (∑ i ∈ s, (v i)^2) - m^2/w := by
  constructor
  · simp_rw [sub_mul, mul_assoc, ← pow_two]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hm, hw, div_mul_cancel₀ _ hp.ne', sub_self]
  · have exp (i : ι) : (v i-m/w*b i)^2 =
        (v i)^2 - (2*m/w)*(v i*b i) + (m/w)^2*(b i)^2 := by ring
    simp_rw [exp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hm, hw]
    field_simp
    ring

/-- The symmetric Gram estimate behind the discarded odd projection. -/
theorem gram {ι : Type} (s : Finset ι) (g : ι → ι → ℝ) (x d : ι → ℝ)
    (sym : ∀ i j, g i j = g j i) (hd : ∀ i, 0 < d i) :
    (∑ i ∈ s, ∑ j ∈ s, |g i j| * (x i*x j)) ≤
    ∑ i ∈ s, (x i)^2/d i * ∑ j ∈ s, |g i j| * d j := by
  let a := fun i j => (x i)^2/d i * (|g i j| * d j)
  have bound (i j : ι) :
      2 * (|g i j| * (x i*x j)) ≤ a i j + a j i := by
    have hi := hd i
    have hj := hd j
    unfold a
    rw [sym j i]
    field_simp
    rw [le_div_iff₀ (mul_pos hi hj)]
    nlinarith only [mul_nonneg (abs_nonneg (g i j)) (sq_nonneg (x i*d j - x j*d i))]
  have calc1 : (∑ i ∈ s, ∑ j ∈ s, a j i) = ∑ i ∈ s, ∑ j ∈ s, a i j :=
    Finset.sum_comm
  have calc2 : (∑ i ∈ s, ∑ j ∈ s, a i j) =
      ∑ i ∈ s, (x i)^2/d i * ∑ j ∈ s, |g i j| * d j := by
    simp_rw [Finset.mul_sum]
    rfl
  have twice := Finset.sum_le_sum (s := s) fun i _ =>
    Finset.sum_le_sum (s := s) fun j _ => bound i j
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at twice
  linarith only [twice, calc1, calc2]

/-- Summing the bounds on the odd Hermite derivatives through order 2K−1. -/
theorem odd_mass (b : ℕ → ℝ)
    (step : ∀ n : ℕ, (2*(n:ℝ)+2)*b (n+1) = (2*(n:ℝ)+1)*b n) (K : ℕ) :
    3 * ∑ j ∈ Finset.range K, (2*(j:ℝ)+2)*b (j+1) =
      2*(K:ℝ)*(2*(K:ℝ)+1)*b K := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, mul_add, ih]
    linarith only [step n, congrArg (fun x : ℝ => (n:ℝ)*x) (step n)]

/-- In the high-degree estimate, increasing the odd index only increases
    the (unnormalized) jump weight. -/
theorem odd_mono (b : ℕ → ℝ) (pos : ∀ n, 0 ≤ b n)
    (step : ∀ n : ℕ, (2*(n:ℝ)+2)*b (n+1) = (2*(n:ℝ)+1)*b n) :
    Monotone (fun i : ℕ => (2*(i:ℝ)+1)*b i) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Nat.cast_succ]
  linarith only [step n, pos (n+1)]

#print axioms projection_loss
#print axioms gram
#print axioms odd_mass
#print axioms odd_mono
#print axioms central_sums
#print axioms slice_weights
#print axioms weighted
#print axioms residual
#print axioms test_gain
#print axioms fixed_test
end AB.Slice
