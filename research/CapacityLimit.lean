import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Algebraic parts of Capacity-Limit.tex.
   The probability and continuum arguments are not formalized here. -/
namespace CapacityLimit

theorem source_remainder (z r : ℝ) :
    z-min z r = max (z-r) 0 := by
  rcases le_total z r with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

theorem cutoff_monotone (z u h : ℝ) (hh : 0 ≤ h) :
    max (z-(u+h)) 0 ≤ max (z-u) 0 :=
  max_le_max (by linarith) le_rfl

theorem shifted_small_mark (z u h : ℝ) (hz : z ≤ h) (hu : 0 ≤ u) :
    max (z-(u+h)) 0 = 0 := by
  exact max_eq_right (by linarith)

theorem cutoff_penalty (v m : ℝ) (hv : -m ≤ v) :
    0 ≤ v+m := by linarith

theorem weighted_comparison (y Y Z W e : ℝ) (h : Z-W ≤ e)
    (h' : y-Y ≤ e) : (y+Z)-(Y+W) ≤ 2*e := by linarith

theorem raised_source (old added cost y z : ℝ)
    (ho : old ≤ cost) (ha : added ≤ y) (he : z = cost+y) :
    old+added ≤ z := by linarith

theorem five_sixths_powers :
    3*((5:ℝ)/6)-2 = 1/2 ∧ 2*((5:ℝ)/6)-2 = -1/3 ∧
    (3:ℝ)+3*(1/8)-4 = -5/8 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem local_laplacian (p c d long : ℝ) (h : p-c = long-d) :
    p = c-d+long := by linarith

theorem corrected_residual
    (du lapu dc lapc h m penalty charge smooth d z scale : ℝ)
    (hu : du-lapu = h+m-charge+penalty)
    (hc : lapc = smooth-scale*d) :
    (du-dc)-(lapu-lapc) =
      h+m-scale*z + scale*(z-d)+penalty+(smooth-charge)-dc := by
  linarith

theorem near_mark (height atMark g d localMass far radius : ℝ)
    (hd : g*d ≤ max atMark 0)
    (hl : localMass ≤ g*d)
    (hf : atMark ≤ height+radius) (hr : 0 ≤ radius) :
    height-localMass-far ≥ min height 0-radius-far := by
  rcases le_total atMark 0 with ha | ha
  · rw [max_eq_right ha] at hd
    linarith [min_le_left height (0:ℝ)]
  · rw [max_eq_left ha] at hd
    linarith [min_le_right height (0:ℝ)]

theorem active_charge (z r : ℝ) (h : min z r < z) :
    min z r = r := by
  rcases le_total z r with ha | ha
  · rw [min_eq_left ha] at h
    exact False.elim (lt_irrefl _ h)
  · exact min_eq_right ha

theorem contact_height (u localMass rest loss : ℝ)
    (h : max u 0-loss ≤ localMass) (hrest : 0 ≤ rest) :
    u-localMass-rest ≤ loss := by
  linarith [le_max_left u (0:ℝ)]

theorem upper_stopping (cost reward terminal value err pen : ℝ)
    (h : value = terminal+reward+pen+err)
    (ht : -cost ≤ terminal) (hp : 0 ≤ pen) :
    reward ≤ value+cost-err := by linarith

theorem lower_stopping (cost reward terminal value err pen : ℝ)
    (h : value = terminal+reward+pen+err)
    (ht : terminal ≤ cost) (hp : pen = 0) :
    value-cost-err ≤ reward := by linarith

theorem smooth_reward (truePay smoothPay start stop : ℝ)
    (h : truePay-smoothPay = start-stop)
    (b : ℝ) (hs : -b ≤ stop) :
    truePay ≤ smoothPay+start+b := by linarith

theorem delay_cancels (realPay smoothPay extra start middle terminal : ℝ)
    (h : realPay-smoothPay = start-middle)
    (he : extra = middle-terminal) :
    realPay+extra-smoothPay = start-terminal := by linarith

theorem full_delay (realPay smoothPay extra start middle terminal : ℝ)
    (h : realPay-smoothPay = start-middle)
    (he : extra = middle-terminal) (ht : terminal = 0) :
    realPay+extra = smoothPay+start := by linarith

theorem restored_horizon (smoothed actual delayed cost lag : ℝ)
    (h : smoothed-delayed ≤ cost) (h' : delayed-actual ≤ lag) :
    smoothed-actual ≤ cost+lag := by linarith

theorem current_scale (a : ℝ) :
    -2*(1+a)+3-2+a = -(1+a) := by ring

theorem slice_jump (fLeft fRight bLeft bRight q : ℝ)
    (h : fLeft=bLeft+q) (h' : fRight=bRight+q) :
    bLeft-bRight=fLeft-fRight := by linarith

theorem averaged_increment (top bottom base inc : ℝ)
    (h : inc = top-bottom) (h0 : 0 ≤ bottom) (h1 : top ≤ base) :
    inc ≤ base := by linarith

theorem branch_threshold (p c equilibrium d : ℝ)
    (h : p*equilibrium-equilibrium=p*d)
    (he : p*c=equilibrium) (hp : 0 < p) :
    equilibrium-c=d := by
  apply mul_left_cancel₀ (ne_of_gt hp)
  linarith

theorem power_derivative (p a height source : ℝ)
    (h : source*height=a) :
    p*source*height=p*a := by rw [mul_assoc, h]

theorem jensen_gap (A a y : ℝ) (ha : 0 < A)
    (hy : y*A^3 = 1) (h : a*y < A/4) : 4*a < A^4 := by
  have h3 : 0 < A^3 := pow_pos ha 3
  have hi := mul_lt_mul_of_pos_right h h3
  have hh : a*y*A^3 = a := by rw [mul_assoc, hy, mul_one]
  linarith

theorem cutoff_scaling (p q amplitude : ℝ) (h : p*q=1) :
    p*(amplitude*q)=amplitude := by
  calc
    _ = amplitude*(p*q) := by ring
    _ = amplitude := by rw [h, mul_one]

theorem critical_scaling :
    (1:ℝ)-1/4-3/4=0 ∧ (1:ℝ)/4-1= -3/4 := by
  constructor <;> ring

end CapacityLimit
#print axioms CapacityLimit.source_remainder
#print axioms CapacityLimit.cutoff_monotone
#print axioms CapacityLimit.shifted_small_mark
#print axioms CapacityLimit.cutoff_penalty
#print axioms CapacityLimit.weighted_comparison
#print axioms CapacityLimit.raised_source
#print axioms CapacityLimit.five_sixths_powers
#print axioms CapacityLimit.local_laplacian
#print axioms CapacityLimit.corrected_residual
#print axioms CapacityLimit.near_mark
#print axioms CapacityLimit.active_charge
#print axioms CapacityLimit.contact_height
#print axioms CapacityLimit.upper_stopping
#print axioms CapacityLimit.lower_stopping
#print axioms CapacityLimit.smooth_reward
#print axioms CapacityLimit.delay_cancels
#print axioms CapacityLimit.full_delay
#print axioms CapacityLimit.restored_horizon
#print axioms CapacityLimit.current_scale
#print axioms CapacityLimit.slice_jump
#print axioms CapacityLimit.averaged_increment
#print axioms CapacityLimit.branch_threshold
#print axioms CapacityLimit.power_derivative
#print axioms CapacityLimit.jensen_gap
#print axioms CapacityLimit.cutoff_scaling
#print axioms CapacityLimit.critical_scaling
