import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Algebraic implications in Immobile-Traps.tex.
   These statements do not formalize probability or stopping theory. -/
namespace ImmobileTraps

theorem heat_residual (a b cur lapG lapZ lapH ξ smooth : ℝ)
    (ha : a - b = ξ + lapG + cur) (hh : lapH = smooth - ξ) :
    a - (lapZ + cur) = (lapG - lapZ - lapH) + smooth + b := by
  linarith

theorem stopped_lower (y g z h run src : ℝ)
    (hg : 0 ≤ g) (hs : 0 ≤ src) (he : y = g-z-h+run+src) :
    -h-z+run ≤ y := by linarith

theorem stopped_upper (y g z h run src cap : ℝ)
    (hg : g ≤ cap) (hs : src = 0) (he : y = g-z-h+run+src) :
    y ≤ -h-z+run+cap := by linarith

theorem terminal_tilts (z h e δ : ℝ)
    (hz : -z ≤ δ*h+e) (hp : z ≤ δ*h+e) :
    -(1+δ)*h-e ≤ -h-z ∧ -h-z ≤ -(1-δ)*h+e := by
  constructor <;> linarith

theorem shell_interpolation {d k : ℝ} (hd : 1 ≤ d) (hd' : d ≤ 3)
    (hk : k = 2-d/2) :
    (2-d)-k+1/8 ≤ -(3:ℝ)/8 ∧ -k+1/8 ≤ -(3:ℝ)/8 ∧
      -16+d+6-k < 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem weighted_average (p h r i : ℝ) (hp : p-h = r-i)
    {a b : ℝ} (hr : r ≤ a) (hi : -i ≤ b) : p ≤ h+a+b := by
  linarith

theorem envelope_step (g z h r e δ : ℝ) (hh : -r ≤ h)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hr : 0 ≤ r)
    (hz : z ≤ δ*h+e) (hg : g ≤ h+z+r) :
    g-2*h ≤ 2*r+e := by
  linarith [mul_nonneg hd hr, mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr hh)]

theorem absorb (budget cost feedback : ℝ) (hb : 0 ≤ budget)
    (hf : feedback ≤ 1/2) (h : budget ≤ cost+feedback*budget) :
    budget ≤ 2*cost := by
  linarith [mul_le_mul_of_nonneg_right hf hb]

theorem stopping_slope (k terminal run h a η : ℝ)
    (hi : -a*h ≤ k) (hp : k-η ≤ -a*terminal + run) :
    a*terminal ≤ a*h + run + η := by linarith

theorem change_terminal (a b v w p c m η : ℝ)
    (hp : -m ≤ p) (hp' : p ≤ m) (ha : a ≤ b)
    (hv : v-η ≤ c-a*p) (hw : c-b*p ≤ w) :
    v-w ≤ (b-a)*m+η ∧ c-b*p ≤ c-a*p+(b-a)*m := by
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hp')]
  · linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hp)]

theorem rare_pair_powers :
    (2:ℝ)+2-2*2 = 0 ∧ 2*((-16:ℝ)+2)+10*2 = -8 := by
  constructor <;> ring

theorem rare_five_powers :
    (3:ℝ)+3*(5-1)*(1/8)-5 = -1/2 ∧
      (3:ℝ)*(5-1)*2+10*5 = 74 := by
  constructor <;> ring

theorem quantile_cap (q b t m j : ℝ) (ht : 0 ≤ t)
    (hm : q*b ≤ m) (hj : j = 8*t*q) :
    b*j ≤ 8*t*m := by
  rw [hj]
  linarith [mul_le_mul_of_nonneg_left hm ht]

theorem range_bound (r q j t p : ℝ) (hq : 0 ≤ q) (hj : 0 < j)
    (h : r*j ≤ 2*t) (hp : p ≤ q*r) (he : j = 8*t*q) :
    p ≤ 1/4 := by
  apply le_of_mul_le_mul_right _ hj
  linarith [mul_le_mul_of_nonneg_left h hq,
    mul_le_mul_of_nonneg_right hp hj.le]

theorem marked_duration (t p paid : ℝ) (ht : 0 ≤ t) (hp : p ≤ 1/4)
    (h : t*(1-p) ≤ paid) : 3*t/4 ≤ paid := by
  linarith [mul_le_mul_of_nonneg_left hp ht]

theorem marked_bias (q mean m : ℝ) (hq : 0 ≤ q) (h : 0 ≤ mean)
    (he : (1-q)*mean = m) : m ≤ mean := by
  linarith [mul_nonneg hq h]

theorem interrupt_policy (full centered bias time p W reward : ℝ)
    (he : full = centered+bias*time) (hl : full-reward ≤ p*W) :
    centered+bias*time-p*W ≤ reward := by linarith

theorem clipped_loss (w w' back p cost S : ℝ) (hp : 0 ≤ p)
    (hb : back ≤ w+cost) (hm : w ≤ S)
    (hl : w'-w ≤ p*back) :
    w'-w ≤ p*(S+cost) := by
  linarith [mul_le_mul_of_nonneg_left (show back ≤ S+cost by linarith) hp]

theorem positive_to_absolute (p n g w : ℝ)
    (h : g-w = p-n) (hw : w ≤ g) :
    p+n ≤ 2*p := by linarith

theorem tilted_duration (value penalty duration cost gap : ℝ)
    (hc : 0 < cost) (hg : cost*gap ≤ value-penalty)
    (hp : value-cost*duration ≤ penalty) : gap ≤ duration := by
  apply le_of_mul_le_mul_left _ hc
  linarith

theorem scaled_overshoot (u v gain loss : ℝ)
    (h : v + gain - loss ≤ u) (hb : 2*loss ≤ gain) :
    gain/2 ≤ u-v := by linarith

theorem balance_exponents {a b : ℝ} (h : b = 1-a) :
    2*b = 2-2*a ∧ 2-2*b = 2*a := by
  constructor <;> linarith

theorem two_scale_density (t later s now rho c : ℝ)
    (hd : later-now ≤ (s-t)*rho)
    (hu : now ≤ c) (hl : 2*c ≤ later) :
    c ≤ (s-t)*rho := by linarith

theorem integrated_incompatibility (a b upper excess : ℝ)
    (hb : 0 < b) (h : a ≤ b*upper)
    (hw : 0 < excess) :
    a < b*(upper+excess) := by
  linarith [mul_pos hb hw]

theorem hardy_cross (x y : ℝ) :
    2*x*y ≤ x^2/2+2*y^2 := by
  nlinarith [sq_nonneg (x-2*y)]

end ImmobileTraps
#print axioms ImmobileTraps.heat_residual
#print axioms ImmobileTraps.stopped_lower
#print axioms ImmobileTraps.stopped_upper
#print axioms ImmobileTraps.terminal_tilts
#print axioms ImmobileTraps.shell_interpolation
#print axioms ImmobileTraps.weighted_average
#print axioms ImmobileTraps.envelope_step
#print axioms ImmobileTraps.absorb
#print axioms ImmobileTraps.stopping_slope
#print axioms ImmobileTraps.change_terminal
#print axioms ImmobileTraps.rare_pair_powers
#print axioms ImmobileTraps.rare_five_powers
#print axioms ImmobileTraps.quantile_cap
#print axioms ImmobileTraps.range_bound
#print axioms ImmobileTraps.marked_duration
#print axioms ImmobileTraps.marked_bias
#print axioms ImmobileTraps.interrupt_policy
#print axioms ImmobileTraps.clipped_loss
#print axioms ImmobileTraps.positive_to_absolute
#print axioms ImmobileTraps.tilted_duration
#print axioms ImmobileTraps.scaled_overshoot
#print axioms ImmobileTraps.balance_exponents
#print axioms ImmobileTraps.two_scale_density
#print axioms ImmobileTraps.integrated_incompatibility
#print axioms ImmobileTraps.hardy_cross
