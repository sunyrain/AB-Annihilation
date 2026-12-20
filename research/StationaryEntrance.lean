import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Scalar steps in Stationary-Entrance.tex. The stochastic, compactness
   and analytic parts of the proof are separate. -/
namespace StationaryEntrance

theorem signed_forward (a b A B : ℝ) :
    -(b+B)/2*(a-A)+(a+A)/2*(B-b) = -a*b+A*B := by ring

theorem signed_backward (a b A B : ℝ) :
    (b+B)/2*(a-A)-(a+A)/2*(B-b) = a*b-A*B := by ring

theorem conserved_columns (a b x y : ℝ) :
    (-b*x+a*y)+(b*x-a*y)=0 := by ring

theorem seed_charge (z w : ℝ) :
    (1+(w+z)/2)-(1+(w-z)/2)=z := by ring

theorem seed_split (d : ℝ) : (1+d)/2+(1-d)/2=1 := by ring

theorem positive_split (d : ℝ) (hl : -1 ≤ d) (hu : d ≤ 1) :
    0 ≤ (1+d)/2 ∧ 0 ≤ (1-d)/2 := by constructor <;> linarith

theorem rescale_flow (r t : ℝ) :
    (1-r)*t=t-r*t := by ring

theorem mesh_duration (l t : ℝ) : t+(l-1)*t=l*t := by ring

theorem riccati (l m : ℝ) :
    l*m-(1+(l-1)*m)=m-1 := by ring

theorem lower_output (l m : ℝ) (hm : 1 ≤ m) :
    1+(l-1)*m ≤ l*m := by linarith [riccati l m]

theorem minimum_bound (a b : ℝ) : min a b + max a b = a+b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm]

theorem product_minimum (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (min a b)^2 ≤ a*b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, sq]
    exact mul_le_mul_of_nonneg_left h ha
  · rw [min_eq_right h, sq]
    exact mul_le_mul_of_nonneg_right h hb

theorem first_induction (l M m C A : ℝ) (h : l ≤ 3/2)
    (hm : 0 ≤ m) (hu : M ≤ l*m) (ha : A ≤ M+C) :
    M/3-C ≤ 2*m-A := by
  linarith [mul_le_mul_of_nonneg_right h hm]

theorem first_contradiction (M C d : ℝ) (hc : 6*C ≤ M)
    (hM : 0 < M) (hd : 0 < d) (h : 36 < d*M) :
    M < d*(M/3-C)^2 := by
  have h1 : (M/6)^2 ≤ (M/3-C)^2 := by
    have hh : 0 ≤ M/6 := by linarith
    have hh' : M/6 ≤ M/3-C := by linarith
    rw [sq, sq]
    exact mul_self_le_mul_self hh hh'
  linarith [mul_le_mul_of_nonneg_left h1 hd.le,
    mul_lt_mul_of_pos_right h hM]

theorem second_induction (M m C A : ℝ)
    (hm : 19*M/20 ≤ m) (ha : A ≤ 3*M/2+C) :
    2*M/5-C ≤ 2*m-A := by linarith

theorem second_contradiction (M C : ℝ) (hc : 5*C ≤ M)
    (h : 144 ≤ M) :
    4*M/3 < (2*M/5-C)^2/4 := by
  have h1 : (M/5)^2 ≤ (2*M/5-C)^2 := by
    rw [sq, sq]
    exact mul_self_le_mul_self (by linarith) (by linarith)
  linarith [mul_nonneg (show 0 ≤ M-144 by linarith) (show 0 ≤ M by linarith)]

theorem attempt (p η e κ : ℝ) :
    p-κ*(p-η-e)=(1-κ)*p+κ*(η+e) := by ring

theorem average_attempt (p η e κ : ℝ) (he : e ≤ η) (hk : 0 ≤ κ) :
    (1-κ)*p+κ*(η+e) ≤ (1-κ)*p+2*κ*η := by
  linarith [mul_le_mul_of_nonneg_left he hk]

theorem geometric_attempts (q η : ℝ) (n : ℕ) :
    q*(q^n+2*η*(1-q^n))+(1-q)*(2*η) =
      q^(n+1)+2*η*(1-q^(n+1)) := by
  rw [pow_succ]
  ring

theorem common_failure (p q η : ℝ) (hp : p ≤ q+2*η*(1-q))
    (hq : 0 ≤ q) (he : 0 ≤ η) : p ≤ q+2*η := by
  linarith [mul_nonneg he hq]

theorem projection_degree (x n m : ℝ) (h : m ≤ n) :
    m*x^2 ≤ n*x^2 := mul_le_mul_of_nonneg_right h (sq_nonneg x)

theorem trace_zero (a b m : ℝ) (ha : a = m) (hb : b = m) :
    a-b = 0 := by linarith

theorem correlated_events (p q r : ℝ) (hp : 3/4 ≤ p) (hq : 3/4 ≤ q)
    (h : p+q-r ≤ 1) : 1/2 ≤ r := by linarith

theorem excess (m : ℝ) (h : 0 ≤ m) (hg : 0 < m^2-m) :
    1 < m := by
  by_contra contra
  have h' : m ≤ 1 := le_of_not_gt contra
  linarith [mul_le_mul_of_nonneg_right h' h]

end StationaryEntrance

#print axioms StationaryEntrance.signed_forward
#print axioms StationaryEntrance.signed_backward
#print axioms StationaryEntrance.conserved_columns
#print axioms StationaryEntrance.seed_charge
#print axioms StationaryEntrance.seed_split
#print axioms StationaryEntrance.positive_split
#print axioms StationaryEntrance.rescale_flow
#print axioms StationaryEntrance.mesh_duration
#print axioms StationaryEntrance.riccati
#print axioms StationaryEntrance.lower_output
#print axioms StationaryEntrance.minimum_bound
#print axioms StationaryEntrance.product_minimum
#print axioms StationaryEntrance.first_induction
#print axioms StationaryEntrance.first_contradiction
#print axioms StationaryEntrance.second_induction
#print axioms StationaryEntrance.second_contradiction
#print axioms StationaryEntrance.attempt
#print axioms StationaryEntrance.average_attempt
#print axioms StationaryEntrance.geometric_attempts
#print axioms StationaryEntrance.common_failure
#print axioms StationaryEntrance.projection_degree
#print axioms StationaryEntrance.trace_zero
#print axioms StationaryEntrance.correlated_events
#print axioms StationaryEntrance.excess
