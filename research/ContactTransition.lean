import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Scalar implications of Contact-Transition.tex. These statements do not
   formalize the Gaussian projection, obstacle problem or branching process. -/
namespace ContactTransition

theorem shell_compensation (outer inner amplitude mass : ℝ)
    (ho : outer*mass=amplitude) (hi : inner=amplitude) :
    -inner+outer*mass=0 := by linarith

theorem shell_decay (cost amount R radius : ℝ) (hr : 0 < R)
    (hc : R*cost ≤ amount) (hb : amount ≤ R*radius) :
    cost ≤ radius := by
  apply le_of_mul_le_mul_left _ hr
  linarith

theorem nested_margin (parent child dist : ℝ)
    (hr : 0 ≤ child) (hs : 16*child ≤ parent)
    (hd : dist ≤ parent/4+child/4+child/2) :
    dist ≤ parent/3 := by linarith

theorem centered_covariance (v w x y t : ℝ)
    (h1 : v-w ≤ t) (h2 : y-x ≤ t) :
    (v-w+y-x)/2 ≤ t := by linarith

theorem noise_frequency (bad total limit n : ℝ)
    (hl : 0 < limit) (hb : limit*bad ≤ total)
    (ht : 4*total ≤ n*limit) : bad ≤ n/4 := by
  apply le_of_mul_le_mul_left _ hl
  linarith

theorem supersolution_lift (new old change norm : ℝ)
    (he : new ≤ old+change+norm) (hn : change ≤ norm) :
    new ≤ old+2*norm := by linarith

theorem boundary_barrier (r z : ℝ) (hr : 0 ≤ r) (hz : z ≤ 1/16) :
    r ≤ 2*r*(1-z) := by
  linarith [mul_le_mul_of_nonneg_left hz hr]

theorem contact_mass (mass forcing error k b lap : ℝ)
    (he : mass=forcing+error)
    (hl : -(k+3*b)*lap ≤ error)
    (hf : 1 ≤ forcing-(k+3*b)*lap) : 1 ≤ mass := by linarith

theorem mean_gap (H h V A a : ℝ) (hx : H = -A)
    (he : h=V-a) (hv : 0 ≤ V) : H-h ≤ a-A := by linarith

theorem local_supremum (v h a low high : ℝ)
    (he : v=h+a) (ha : a ≤ high) :
    v ≤ max (h+low) 0+(high-low) := by
  linarith [le_max_left (h+low) 0]

theorem many_boxes (n mass total : ℝ) (hn : 0 ≤ n)
    (hm : 1 ≤ mass) (ht : n/2*mass ≤ total) :
    n/2 ≤ total := by
  linarith [mul_le_mul_of_nonneg_left hm hn]

theorem parent_test (b hidden visible actual : ℝ)
    (h : actual ≤ visible+hidden)
    (hv : visible ≤ b*(1-hidden/b)) (hb : 0 < b) :
    actual ≤ b := by
  rw [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt hb)] at hv
  linarith

theorem all_completions (bound factor visible hidden total : ℝ)
    (ht : total ≤ visible+hidden) (hh : hidden ≤ bound*factor)
    (hv : visible ≤ bound*(1-factor)) : total ≤ bound := by linarith

theorem translated_parent (b change r visible : ℝ)
    (hc : change+2*b*r ≤ b/2)
    (hv : visible ≤ b/2+change+b*r) :
    visible ≤ b*(1-r) := by linarith

theorem harmonic_reset (h b l s : ℝ)
    (hs : 0 ≤ s) (hh : h ≤ b*s) :
    h-(b+l+1)*s ≤ -l*s := by linarith

theorem revealed_obstacle (old raised shown r b c : ℝ)
    (ho : old ≤ c*r) (hr : raised ≤ old+r)
    (hs : shown ≤ raised+2*b*r) :
    shown ≤ (c+1+2*b)*r := by linarith

theorem scale_reset (a r c k b seen actual : ℝ)
    (hr : 0 ≤ r) (hk : k=c+4*b+4) (ha : 2*a ≤ r)
    (hs : seen ≤ (c+1+2*b)*r)
    (ht : actual ≤ seen+2*b*r+2*a) :
    actual ≤ k*r := by
  rw [hk]
  linarith

theorem inherited_height (value inherited inner bound : ℝ)
    (hv : value ≤ inherited+inner) (hi : inherited ≤ -bound) :
    value ≤ inner-bound := by linarith

theorem inverse_cubic_scale (r y : ℝ) :
    (r*y)^3 = r^3*y^3 := by ring

theorem surviving_scales (N good lost kept : ℝ)
    (hg : N/2 ≤ good) (hl : lost ≤ N/4)
    (hk : good-lost ≤ kept) : N/4 ≤ kept := by linarith

theorem scale_covariance (r s : ℝ) :
    r⁻¹ ^ 3 * s ^ 3 = (s/r)^3 := by
  rw [div_eq_mul_inv, mul_pow, mul_comm]

theorem shifted_exponent (x d : ℝ) :
    -((x+d)^2)/2 + x^2/2 = -(x*d)-d^2/2 := by ring

theorem bounded_loss (x b mass cap : ℝ)
    (hx : x ≤ b) (hs : mass ≤ cap) :
    -b-cap/2 ≤ -x-mass/2 := by linarith

theorem weighted_offspring (a p q z : ℝ)
    (ha : 0 ≤ a) (hp : p ≤ q) (hz : a*q ≤ z) :
    a*p ≤ z := le_trans (mul_le_mul_of_nonneg_left hp ha) hz

theorem fixed_loss (n N k c : ℝ) (hN : 0 < N)
    (h : c*N < k*n) : c < k/N*n := by
  rw [div_mul_eq_mul_div, lt_div_iff₀ hN]
  exact h

theorem separation_gain (n N c k : ℝ) (hn : N ≤ 4*n)
    (hp : 0 < n) (hc : 0 ≤ c) (hk : 4*c < k) :
    c*N < k*n := by
  linarith [mul_le_mul_of_nonneg_left hn hc, mul_lt_mul_of_pos_right hk hp]

theorem pair_count_exponent (k l : ℝ) :
    l+2*(k-l-1)-2*k = -l-2 := by ring

theorem second_moment_exponent (k : ℝ) :
    k-2*(k+1) = -k-2 := by ring

theorem variance_normalization (mean second pairs : ℝ)
    (h : pairs=second-mean) :
    second-mean^2=pairs+mean-mean^2 := by linarith

theorem entrance_normalization (mass first second : ℝ) :
    let plus := (1-second+first)/2
    let minus := (1-second-first)/2
    let empty := second-mass
    plus+minus+mass+empty=1 ∧ plus-minus=first ∧ plus+minus+second=1 := by
  dsimp
  refine ⟨?_, ?_, ?_⟩ <;> ring

#print axioms shell_compensation
#print axioms shell_decay
#print axioms nested_margin
#print axioms centered_covariance
#print axioms noise_frequency
#print axioms supersolution_lift
#print axioms boundary_barrier
#print axioms contact_mass
#print axioms mean_gap
#print axioms local_supremum
#print axioms many_boxes
#print axioms parent_test
#print axioms all_completions
#print axioms translated_parent
#print axioms harmonic_reset
#print axioms revealed_obstacle
#print axioms scale_reset
#print axioms inherited_height
#print axioms inverse_cubic_scale
#print axioms surviving_scales
#print axioms scale_covariance
#print axioms shifted_exponent
#print axioms bounded_loss
#print axioms weighted_offspring
#print axioms fixed_loss
#print axioms separation_gain
#print axioms pair_count_exponent
#print axioms second_moment_exponent
#print axioms variance_normalization
#print axioms entrance_normalization

end ContactTransition
