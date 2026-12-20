import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Selected order and normalization checks in Typical-Entrance.tex.
   The probability, recurrence and PDE proofs are in the accompanying note. -/
namespace TypicalEntrance

theorem scale_species (k t d : ℝ) :
    k*t*(d^2*t)=k*(d*t)^2 := by ring

theorem scale_reaction (k a b : ℝ) :
    k*(k*a*b)=(k*a)*(k*b) := by ring

theorem scale_composition (k d t r : ℝ) :
    r*(k*t*r)*(d*t)^2=(k*t)*(d*t*r)^2 := by
  ring

theorem drift_difference (m u v n l : ℝ) :
    m*n-u-(m*l-v)=m*(n-l)-(u-v) := by ring

theorem drift_sum (m x y u v : ℝ) :
    m*(x+y)-(u+v)=(m*x-u)+(m*y-v) := by ring

theorem drift_upper (d e k n c : ℝ) (he : 0 ≤ e) (hk : k ≤ n)
    (h : d ≤ e*k+c) : d ≤ e*n+c := by
  linarith [mul_le_mul_of_nonneg_left hk he]

theorem drift_lower (d s e k n c : ℝ) (he : 0 ≤ e) (hk : 0 ≤ k)
    (h : s-d ≤ e*(n-k)+c) : s-e*n-c ≤ d := by
  linarith [mul_nonneg he hk]

theorem drift_both (d s e k n c a : ℝ) (he : 0 ≤ e)
    (hk : 0 ≤ k) (hkn : k ≤ n) (ha : 0 ≤ a) (hs : -a ≤ s)
    (h : d ≤ e*k+c) (h' : s-d ≤ e*(n-k)+c) :
    -(a+e*n+c) ≤ d ∧ d ≤ a+e*n+c := by
  constructor
  · linarith [drift_lower d s e k n c he hk h']
  · linarith [drift_upper d e k n c he hkn h]

theorem packing (a n b e : ℝ) (h : 4*b < n*(a-4*e)) :
    2*b+2*e*n < n*(a/2) := by linarith

theorem energy_exponent (eta p : ℝ) (h : eta*(1+2*p) < 1) :
    -1/4+eta*(1/4+p/2) < 0 := by linarith

theorem shift_correction (a u w m : ℝ) :
    (a-u-w)-(m-u)=a-m-w := by ring

theorem drift_factor (m k a u x l : ℝ) (hm : m = 1+k/2) :
    l+a-u-x-a=(m*l-u)-k*l/2-x := by rw [hm]; ring

theorem slack_sum (x y z d e : ℝ) :
    (y-x-d)+(z-y-e)=z-x-(d+e) := by ring

theorem no_slack (d e f : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 ≤ f) (h : d+e+f=0) : e=0 := by linarith

theorem residual (u a c m f : ℝ) (hu : 0 ≤ u)
    (hm : 0 ≤ m) (hc : c ≤ a) (hf : f ≤ 1) (h : c*m ≤ u) :
    max 0 (f*u-a*m) ≤ u-c*m := by
  apply max_le
  · linarith
  · linarith [mul_le_mul_of_nonneg_left hf hu,
       mul_le_mul_of_nonneg_right hc hm]

theorem product_comparison (u r c m w : ℝ) (hw : 0 ≤ w)
    (h : r ≤ u-c*m) : w*c*m+w*r ≤ w*u := by
  linarith [mul_le_mul_of_nonneg_left h hw]

theorem shifted_gain (a b c d : ℝ) (h : c*a+d*a ≤ b) :
    (c+d)*a ≤ b := by linarith

theorem interpolation_gap (k q : ℝ) (h : (2-k)*q=4) :
    2*(q-1)-k*(q+1)=2-k := by linarith

theorem perturbed_gap (gamma p eta : ℝ) (h : eta*(1-gamma) < gamma-p) :
    -1 < -(1+eta)*(1-gamma)-p := by linarith

theorem energy_monotonic (d g r : ℝ) (hg : 0 ≤ g) (hr : r ≤ 0)
    (h : d = -g+r) : d ≤ 0 := by linarith

theorem energy_zero (g r : ℝ) (hg : 0 ≤ g) (hr : r ≤ 0)
    (h : 0 = -g+r) : g=0 ∧ r=0 := by constructor <;> linarith

theorem rate_endpoint (u v a b m : ℝ) (h : v=u+a-b) :
    v-m=(u-m)+a-b := by linarith

theorem rate_abs (u g m : ℝ) (h : u ≤ g) :
    |u-m| ≤ |g-m|+g-u := by
  apply abs_le.mpr
  constructor
  · linarith [neg_le_abs (g-m)]
  · linarith [le_abs_self (g-m)]

theorem rate_gap (u g m : ℝ) (h : u ≤ g) :
    |u-m| ≤ 2*|g-m|+m-u := by
  linarith [rate_abs u g m h, le_abs_self (g-m)]

theorem triangle_weight (n k : ℝ) :
    (n-k)^2+2*k*(n-k)+k^2=n^2 := by ring

theorem dimension_conversion (k v c : ℝ) (h : c*k=2*v) :
    c*(4-k)=4*c-2*v := by linarith

end TypicalEntrance
#print axioms TypicalEntrance.scale_species
#print axioms TypicalEntrance.scale_reaction
#print axioms TypicalEntrance.scale_composition
#print axioms TypicalEntrance.drift_difference
#print axioms TypicalEntrance.drift_sum
#print axioms TypicalEntrance.drift_upper
#print axioms TypicalEntrance.drift_lower
#print axioms TypicalEntrance.drift_both
#print axioms TypicalEntrance.packing
#print axioms TypicalEntrance.energy_exponent
#print axioms TypicalEntrance.shift_correction
#print axioms TypicalEntrance.drift_factor
#print axioms TypicalEntrance.slack_sum
#print axioms TypicalEntrance.no_slack
#print axioms TypicalEntrance.residual
#print axioms TypicalEntrance.product_comparison
#print axioms TypicalEntrance.shifted_gain
#print axioms TypicalEntrance.interpolation_gap
#print axioms TypicalEntrance.perturbed_gap
#print axioms TypicalEntrance.energy_monotonic
#print axioms TypicalEntrance.energy_zero
#print axioms TypicalEntrance.rate_endpoint
#print axioms TypicalEntrance.rate_abs
#print axioms TypicalEntrance.rate_gap
#print axioms TypicalEntrance.triangle_weight
#print axioms TypicalEntrance.dimension_conversion
