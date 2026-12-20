import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Scalar identities and order comparisons in Unfrozen-Measure.tex.
   No claim is made here about the analytical limiting arguments. -/
namespace UnfrozenMeasure

theorem charge_projection (a b w h : ℝ) :
    h*(a-b-w)-(h-1)*(a-b)=a-b-h*w := by ring

theorem heat_projection (a b m h : ℝ) :
    h*(a-m)-(a-b)-(h-1)*a=b-h*m := by ring

theorem potential_sum (a b m w : ℝ) :
    (a-b-w)+(b-m)=a-m-w := by ring

theorem dyadic_potential (x y a b : ℝ) :
    x-y+(a-b)=x+a-(y+b) := by ring

theorem dyadic_upper (x y a b : ℝ) (hy : 0 ≤ y) (hb : 0 ≤ b) :
    x-y+(a-b) ≤ x+a := by linarith

theorem dyadic_slack (x y a b d : ℝ) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (hd : x-y=a-b+d) :
    d ≤ x+b := by linarith

theorem covariance_self (s t : ℝ) :
    (s+t)^2-4*s*t=(s-t)^2 := by ring

theorem covariance_nonnegative (s t : ℝ) :
    4*s*t ≤ (s+t)^2 := by linarith [sq_nonneg (s-t)]

theorem adjacent_difference (s t v : ℝ) :
    2*t*(s+v)-(s+t)*(t+v)=(t-s)*(v-t) := by ring

theorem adjacent_upper (s t v : ℝ) :
    2*(s+t)*(t+v)-2*t*(s+v)=2*(s*v+t^2) := by ring

theorem adjacent_gain (s t v : ℝ) (h : s < t) (h' : t < v) :
    (s+t)*(t+v) < 2*t*(s+v) := by
  linarith [adjacent_difference s t v,
    mul_pos (sub_pos.mpr h) (sub_pos.mpr h')]

theorem adjacent_bound (s t v : ℝ) (hs : 0 < s) (hv : 0 < v) :
    2*t*(s+v) < 2*(s+t)*(t+v) := by
  linarith [adjacent_upper s t v, mul_pos hs hv, sq_nonneg t]

theorem weighted_normalization (s t : ℝ) :
    4*t^2*(s*(s+t)^2) = t*(4*s*t)*(s+t)^2 := by ring

theorem logarithmic_weight (k a b z l : ℝ) :
    l+(a-(1+k/2)*l-z)-b = -k*l/2-z+(a-b) := by ring

theorem logarithmic_gain (k a b z l : ℝ) (h : b ≤ a) :
    -k*l/2-z ≤ l+(a-(1+k/2)*l-z)-b := by linarith

theorem composition (k l d x y : ℝ) :
    -k*(l+d)/2-(x+y)=(-k*l/2-x)+(-k*d/2-y) := by ring

theorem cutoff_residual (a m c f : ℝ) (ha : 0 ≤ a)
    (hm : c*m ≤ a) (hf : f ≤ 1) :
    max 0 (f*a-c*m) ≤ a-c*m := by
  apply max_le
  · linarith
  · linarith [mul_le_mul_of_nonneg_right hf ha]

theorem positive_comparison (a b m c f w : ℝ)
    (ha : 0 ≤ a) (hm : c*m ≤ a) (hf : f ≤ 1) (hw : 0 ≤ w)
    (ht : w*a ≤ b) :
    w*max 0 (f*a-c*m) ≤ b-c*(w*m) := by
  linarith [mul_le_mul_of_nonneg_left (cutoff_residual a m c f ha hm hf) hw]

theorem coefficient_gain (a m c d : ℝ) (h : d*m ≤ a-c*m) :
    (c+d)*m ≤ a := by linarith

theorem strict_choice (k q : ℝ) (hk : 0 < k) (hq : 0 < q)
    (h : (2-k)*q=4) : 2 < q := by linarith [mul_pos hk hq]

theorem interpolation_ratio (q : ℝ) :
    (q^2-q)*(q+1)=q*(q^2-1) := by ring

theorem integration_gap (k q : ℝ) (h : (2-k)*q=4) :
    2*(q-1)-k*(q+1)=2-k := by linarith

theorem integration_strict (k q : ℝ) (hk : k < 2)
    (h : (2-k)*q=4) : k*(q+1) < 2*(q-1) := by
  linarith [integration_gap k q h]

theorem critical_failure (q : ℝ) :
    2*(q-1) < 2*(q+1) := by linarith

theorem radial_exponent (k : ℝ) (h : k < 2) :
    -1 < 3-2*k := by linarith

theorem local_dimension (k : ℝ) (hk : 0 < k) (h : k < 2) :
    2 < 4-k ∧ 4-k < 4 := by constructor <;> linarith

theorem energy_zero (g r : ℝ) (hg : 0 ≤ g) (hr : r ≤ 0) (h : 0 = -g+r) :
    g = 0 ∧ r = 0 := by constructor <;> linarith

end UnfrozenMeasure
#print axioms UnfrozenMeasure.charge_projection
#print axioms UnfrozenMeasure.heat_projection
#print axioms UnfrozenMeasure.potential_sum
#print axioms UnfrozenMeasure.dyadic_potential
#print axioms UnfrozenMeasure.dyadic_upper
#print axioms UnfrozenMeasure.dyadic_slack
#print axioms UnfrozenMeasure.covariance_self
#print axioms UnfrozenMeasure.covariance_nonnegative
#print axioms UnfrozenMeasure.adjacent_difference
#print axioms UnfrozenMeasure.adjacent_upper
#print axioms UnfrozenMeasure.adjacent_gain
#print axioms UnfrozenMeasure.adjacent_bound
#print axioms UnfrozenMeasure.weighted_normalization
#print axioms UnfrozenMeasure.logarithmic_weight
#print axioms UnfrozenMeasure.logarithmic_gain
#print axioms UnfrozenMeasure.composition
#print axioms UnfrozenMeasure.cutoff_residual
#print axioms UnfrozenMeasure.positive_comparison
#print axioms UnfrozenMeasure.coefficient_gain
#print axioms UnfrozenMeasure.strict_choice
#print axioms UnfrozenMeasure.interpolation_ratio
#print axioms UnfrozenMeasure.integration_gap
#print axioms UnfrozenMeasure.integration_strict
#print axioms UnfrozenMeasure.critical_failure
#print axioms UnfrozenMeasure.radial_exponent
#print axioms UnfrozenMeasure.local_dimension
#print axioms UnfrozenMeasure.energy_zero
