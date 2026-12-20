import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Algebraic implications of Contact-Gauge.tex. Probabilistic comparisons,
   the inverse-cubic equation and Hausdorff arguments are not formalized. -/
namespace ContactGauge

theorem local_radius (diam : ℝ) (h : diam^2 ≤ 3/16^2) :
    diam ≤ (7/8)/8 := by
  linarith [sq_nonneg (diam-7/64)]

theorem group_separation (L : ℝ) (hl : 0 < L) :
    32/(16*L)=2/L := by
  apply (div_eq_div_iff (ne_of_gt (by linarith : 0 < 16*L)) (ne_of_gt hl)).mpr
  ring

theorem moment_absorption (single rest goal M : ℝ)
    (hs : single ≤ M/2) (hr : rest ≤ goal/2)
    (hm : M ≤ single+rest) : M ≤ goal := by linarith

theorem mesh_count (m L : ℝ)
    (hl : L^3 ≤ 8*m) : m+L^3-1 ≤ 9*m := by linarith

theorem factorial_power (d alpha beta m : ℝ)
    (hd : d=3-alpha) (hb : beta=alpha/3) :
    m-m*d/3=m*beta := by rw [hd, hb]; ring

theorem paired_factorials (two single c : ℝ)
    (h : two ≤ c^2*single^2) : two ≤ (c*single)^2 := by
  rw [mul_pow]
  exact h

theorem weight_split (o i : ℝ) :
    (o+i)^2/8 ≤ o^2/4+i^2/4 := by linarith [sq_nonneg (o-i)]

theorem density_balance (alpha d m : ℝ) (hd : d+alpha=3) :
    -3+(m+1)*d+alpha-m*d=0 := by linarith

theorem tail_choice (base h m : ℝ)
    (hc : 0 < h) (hm : base*m ≤ h/2) : base*m/h ≤ 1/2 := by
  apply (div_le_iff₀ hc).mpr
  linarith

theorem net_coarse (n k : ℝ) :
    -2*n-(n-k)+2*k = -3*(n-k) := by ring

theorem net_fine (n k : ℝ) :
    -2*n-(k-n)+2*k = k-n := by ring

theorem shift_quadratic (c K a L : ℝ) :
    (c*K+8*a*L)^2 ≤ 2*c^2*K^2+128*a^2*L^2 := by
  linarith [sq_nonneg (c*K-8*a*L)]

theorem shift_density (w h : ℝ) :
    (w^2-(w-h)^2)/2=w*h-h^2/2 := by ring

theorem packing_gain (d alpha : ℝ) (hd : d=3-alpha) :
    3-d=alpha := by linarith

theorem high_volume_scale (beta alpha : ℝ)
    (ha : 0 < alpha) (hb : beta=alpha/3) :
    1/beta=3/alpha := by
  rw [hb]
  apply (div_eq_div_iff (ne_of_gt (by linarith : 0 < alpha/3)) (ne_of_gt ha)).mpr
  ring

theorem spatial_gap (theta : ℝ) (ht : theta ≤ 1/8) :
    (1+theta)/2 < 1-theta := by linarith

theorem containment (r ell theta : ℝ) (hr : 0 < r)
    (hl : ell ≤ r/4) (ht : theta ≤ 1/8) :
    r+theta*r+ell < 2*r := by
  linarith [mul_le_mul_of_nonneg_right ht (le_of_lt hr)]

theorem host_cost (outer inner r l A B : ℝ)
    (ho : 0 ≤ outer) (hi : 0 ≤ inner)
    (hr : 0 < r) (hout : outer ≤ A*r) (hin : inner ≤ B*(l/r)) :
    outer*inner ≤ A*B*l := by
  have ha : 0 ≤ A := le_of_mul_le_mul_right (by linarith : 0*r ≤ A*r) hr
  have h1 := mul_le_mul_of_nonneg_right hout hi
  have h2 := mul_le_mul_of_nonneg_left hin (mul_nonneg ha (le_of_lt hr))
  calc
    outer*inner ≤ A*r*(B*(l/r)) := le_trans h1 h2
    _ = A*B*l := by
      rw [← mul_assoc, mul_right_comm A r B, mul_assoc, mul_div_cancel₀ _ (ne_of_gt hr)]

theorem absolute_change (w y A : ℝ)
    (hp : w-y-A ≤ 0) (hn : -w+y-A ≤ 0)
    (hy : -A ≤ y) (hz : y ≤ A) : -2*A ≤ w ∧ w ≤ 2*A := by
  constructor <;> linarith

theorem exterior_barrier (amplitude s distance theta r : ℝ)
    (ha : 0 ≤ amplitude) (hs : s ≤ theta*r) (ht : 0 ≤ theta)
    (hr : 0 < r) (hd : r/2 ≤ distance) :
    2*amplitude*s/distance ≤ 4*amplitude*theta := by
  apply (div_le_iff₀ (by linarith : 0 < distance)).mpr
  have hu := mul_le_mul_of_nonneg_left hs ha
  have hv := mul_le_mul_of_nonneg_left hd (mul_nonneg ha ht)
  linarith

theorem decayed_influence (root theta M change : ℝ)
    (ht : theta=root^2)
    (hm : change ≤ 8*root*theta*M) :
    change ≤ 8*root^3*M := by rw [ht] at hm; linarith

theorem boundary_budget (K cost ordinary tail gain : ℝ)
    (h : cost ≤ ordinary+tail+gain) (ho : ordinary ≤ K/2)
    (ht : tail ≤ K/4) (hg : gain ≤ K/4) : cost ≤ K := by linarith

theorem parameter_order (theta root M c t : ℝ)
    (ht : 0 ≤ theta) (hp : 0 ≤ t) (h : c*root*M ≤ 1/4) :
    c*root*theta*M*t ≤ theta*t/4 := by
  linarith [mul_le_mul_of_nonneg_right h (mul_nonneg ht hp)]

theorem incompatible_pair (p bad : ℝ)
    (hp : 0 < p) (hb : 0 ≤ bad) (h : p*bad ≤ 0) : bad=0 := by
  by_contra hne
  have hpos := lt_of_le_of_ne hb (Ne.symm hne)
  linarith [mul_pos hp hpos]

theorem conditional_product (success fail joint tail : ℝ)
    (hs : 0 ≤ success) (hf : fail ≤ tail)
    (hj : joint ≤ success*fail) :
    joint ≤ success*tail :=
  le_trans hj (mul_le_mul_of_nonneg_left hf hs)

theorem blocked_count (active blocked expected : ℝ)
    (he : 0 < expected) (ha : expected/2 ≤ active)
    (hb : active ≤ blocked) : 1 ≤ 2*blocked/expected := by
  apply (le_div_iff₀ he).mpr
  linarith

theorem failure_sum (n p lambda block small loss : ℝ)
    (hl : 0 < lambda) (hb : block ≤ n*small+loss*p)
    (hp : p=lambda) :
    2*block/lambda ≤ 2*(n*small)/lambda+2*loss := by
  apply (div_le_iff₀ hl).mpr
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hl)]
  rw [hp] at hb
  linarith

theorem gauge_balance (d alpha : ℝ)
    (h : d=3-alpha) : -3+alpha+d=0 := by linarith

theorem disjoint_cover (h k cost mass : ℝ)
    (hh : 0 < h)
    (hc : h*cost ≤ k*mass) : cost ≤ k*mass/h := by
  apply (le_div_iff₀ hh).mpr
  linarith

theorem tail_to_moment (q c m f : ℝ)
    (hc : 0 ≤ c) (hf : f ≤ m) (hq : c*m ≤ q) :
    c*f ≤ q := le_trans (mul_le_mul_of_nonneg_left hf hc) hq

theorem time_scaling (d alpha : ℝ) (hd : d=3-alpha) :
    (d-3)/2 = -alpha/2 := by linarith

theorem last_contact (early middle late : ℝ) :
    early-late = (early-middle)+(middle-late) := by ring

theorem product_cover (s t width n : ℝ)
    (hs : 0 < s) (hw : width ≤ s)
    (hn : n ≤ 1+t/s) (hp : 0 ≤ n) :
    n*width ≤ s+t := by
  have h1 := mul_le_mul_of_nonneg_left hw hp
  have h2 := mul_le_mul_of_nonneg_right hn (le_of_lt hs)
  rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hs)] at h2
  exact le_trans h1 h2

end ContactGauge

#print axioms ContactGauge.local_radius
#print axioms ContactGauge.group_separation
#print axioms ContactGauge.moment_absorption
#print axioms ContactGauge.mesh_count
#print axioms ContactGauge.factorial_power
#print axioms ContactGauge.paired_factorials
#print axioms ContactGauge.weight_split
#print axioms ContactGauge.density_balance
#print axioms ContactGauge.tail_choice
#print axioms ContactGauge.net_coarse
#print axioms ContactGauge.net_fine
#print axioms ContactGauge.shift_quadratic
#print axioms ContactGauge.shift_density
#print axioms ContactGauge.packing_gain
#print axioms ContactGauge.high_volume_scale
#print axioms ContactGauge.spatial_gap
#print axioms ContactGauge.containment
#print axioms ContactGauge.host_cost
#print axioms ContactGauge.absolute_change
#print axioms ContactGauge.exterior_barrier
#print axioms ContactGauge.decayed_influence
#print axioms ContactGauge.boundary_budget
#print axioms ContactGauge.parameter_order
#print axioms ContactGauge.incompatible_pair
#print axioms ContactGauge.conditional_product
#print axioms ContactGauge.blocked_count
#print axioms ContactGauge.failure_sum
#print axioms ContactGauge.gauge_balance
#print axioms ContactGauge.disjoint_cover
#print axioms ContactGauge.tail_to_moment
#print axioms ContactGauge.time_scaling
#print axioms ContactGauge.last_contact
#print axioms ContactGauge.product_cover
