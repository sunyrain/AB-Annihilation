import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Selected finite transformations and the limiting squeeze in Exact-Exponent.tex.
For the latter, t = log(1 / h) and the exponents are minus log probability
divided by t. The two exponential inequalities and the reference limit
are inputs. This file does not construct the random fields.
-/
namespace ExactExponent
open Filter
open scoped Topology

section Transfer

/-- If exp(-f t) is at most the sum of two exponentials, one exponent
must be at most f + e once e t ≥ 1. -/
theorem split_exponential (t f x y e : ℝ) (ht : 0 < t) (he : 1 ≤ e*t)
    (bound : Real.exp (-f*t) ≤ Real.exp (-x*t) + Real.exp (-y*t)) :
    x ≤ f+e ∨ y ≤ f+e := by
  by_contra! h
  have ha : Real.exp (-x*t) < Real.exp (-(f+e)*t) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg h.1) ht)
  have hb : Real.exp (-y*t) < Real.exp (-(f+e)*t) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg h.2) ht)
  have hc : 2 ≤ Real.exp (e*t) := by linarith [Real.add_one_le_exp (e*t)]
  have hd := mul_le_mul_of_nonneg_left hc (Real.exp_pos (-(f+e)*t)).le
  rw [← Real.exp_add, show -(f+e)*t+e*t = -f*t by ring] at hd
  linarith

def compareRates (t q e f g : ℝ) : Prop :=
  Real.exp (-f*t) ≤ Real.exp (-(q+1)*t) + Real.exp (-((1-e)*g-e)*t)

theorem rate_squeeze (t f g q e : ℝ)
    (ht : 0 < t) (hq : 0 ≤ q) (he : 0 < e) (he' : e ≤ 1/4)
    (ht' : 1 ≤ e*t) (hg : |g-q| < e)
    (hf : compareRates t q e f g) (hr : compareRates t q e g f) :
    |f-q| ≤ 2*e*(q+3) := by
  have lo := (abs_lt.mp hg).1
  have hi := (abs_lt.mp hg).2
  have pos : 0 < 1-e := by linarith
  have qpos : 0 ≤ e*q := mul_nonneg he.le hq
  have fwd := split_exponential t f (q+1) ((1-e)*g-e) e ht ht' hf
  have rev := split_exponential t g (q+1) ((1-e)*f-e) e ht ht' hr
  apply abs_le.mpr
  constructor
  · rcases fwd with h | h
    · linarith
    · have hu := mul_lt_mul_of_pos_left lo pos
      nlinarith [sq_nonneg e]
  · have h := rev.resolve_left (by linarith)
    have h' : (1-e)*(f-q) ≤ e*(q+3) := by linarith
    have h'' : (1-e)*(2*e*(q+3)) ≥ e*(q+3) := by
      have := mul_nonneg (show 0 ≤ 1-2*e by linarith)
                          (show 0 ≤ e*(q+3) by positivity)
      linarith
    exact le_of_mul_le_mul_left (h'.trans h'') pos

/-- Both directions of the small-ball comparison imply the exact same
limiting exponent. Constants in the comparison can first be absorbed by
decreasing the input loss and taking t large. -/
theorem transfer_limit (f g : ℝ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hg : Tendsto g atTop (𝓝 q))
    (h : ∀ e : ℝ, 0 < e → e ≤ 1/4 →
       ∀ᶠ t in atTop, compareRates t q e (f t) (g t) ∧
                      compareRates t q e (g t) (f t)) :
    Tendsto f atTop (𝓝 q) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let e := min (1/4 : ℝ) (ε/(4*(q+3)))
  have hp : 0 < 4*(q+3) := by positivity
  have he : 0 < e := by unfold e; positivity
  have hs : e ≤ 1/4 := min_le_left _ _
  have he' : e*(4*(q+3)) ≤ ε := (le_div_iff₀ hp).mp (min_le_right _ _)
  filter_upwards [eventually_ge_atTop (1/e), Metric.tendsto_nhds.mp hg e he,
                  h e he hs] with t ht tg hfg
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have ht1 : 1 ≤ e*t := by rw [mul_comm]; exact (div_le_iff₀ he).mp ht
  rw [Real.dist_eq] at tg ⊢
  exact (rate_squeeze t (f t) (g t) q e ht0 hq he hs ht1 tg hfg.1 hfg.2).trans_lt
    (by linarith)

end Transfer

section MeshAndLine

theorem mesh_gradient (u a b : ℝ) (hu : u ≠ 0) :
    b * (a/(u/b)^3) = a*(b^2)^2/u^3 := by
  field_simp
  ring

theorem ring_difference (a b c x : ℝ) :
    (a-(b+x))^2+((b+x)-c)^2-((a-b)^2+(b-c)^2) =
      2*x*(2*b-a-c)+2*x^2 := by ring

theorem cutoff_contraction (L e z : ℝ) (hL : 0 ≤ L)
    (h : z ≤ e + L/(1+L)*z) : z ≤ (1+L)*e := by
  have ht : 0 < 1+L := by positivity
  field_simp at h
  have := (le_div_iff₀ ht).mp h
  linarith

theorem potential_rescale (p a y : ℝ) (hy : y ≠ 0) :
    (4*p)*(a/(2*(y^2/(4*p)))) = (16*p^2*a)/(2*y^2) := by
  field_simp
  ring

theorem ground_function (r y : ℝ) (hy : y ≠ 0) :
    ((r/y-y)^2-r/y^2-1)/2-(y^2+r*(r-1)/y^2)/2 = -(r+1/2) := by
  field_simp
  ring

theorem square_generator (r y u v : ℝ) (hy : y ≠ 0) :
    (2*u+4*y^2*v)/2+(r/y-y)*(2*y*u) =
    2*y^2*v+(2*r+1-2*y^2)*u := by
  field_simp
  ring

theorem indicial (q r : ℝ) (h : q = 2*r+1) :
    (q-1)*(q-3) = 4*r*(r-1) := by rw [h]; ring

def denom (l u : ℝ) := 1+l*(1-u)
noncomputable def tilt (l u : ℝ) := l*u / denom l u

theorem denom_pos (l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ 1) :
    0 < denom l u := by
  unfold denom
  linarith [mul_nonneg hl (sub_nonneg.mpr hu)]

theorem compose_denom (l u v : ℝ) (h : denom l u ≠ 0) :
    denom l u * denom (tilt l u) v = denom l (u*v) := by
  unfold tilt denom at *
  field_simp
  ring

theorem compose_tilt (l u v : ℝ) (h : denom l u ≠ 0) :
    tilt (tilt l u) v = tilt l (u*v) := by
  change (tilt l u * v)/denom (tilt l u) v = l*(u*v)/denom l (u*v)
  rw [← compose_denom l u v h]
  rw [show tilt l u * v = l*(u*v)/denom l u by unfold tilt; ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem laplace_generator (q z t : ℝ) :
    -q*t+(2*t+2*t^2)*z = 2*z*t^2+(q-2*z)*(-t) := by ring

theorem pair_transform (l w u : ℝ) (h : denom l u ≠ 0) :
    denom l u * (1+w+tilt l u) = (1+l)*(1+w)-l*w*u := by
  unfold tilt denom at *
  field_simp
  ring

theorem gamma_balance (q a p : ℝ) (h : (q-1)*(q-3) = 64*p^2*a) (hp : 0 < p) :
    ((q-1)/2)*((q-3)/2)/(4*p)^2 = a := by
  field_simp
  linarith

end MeshAndLine

section Root

noncomputable def exponent (p a : ℝ) := 2+Real.sqrt (1+64*p^2*a)
noncomputable def transition (p : ℝ) := 15/(64*p^2)

theorem root_relation (p a : ℝ) (ha : 0 ≤ a) :
    (exponent p a-1)*(exponent p a-3) = 64*p^2*a := by
  unfold exponent
  nlinarith [Real.sq_sqrt (show 0 ≤ 1+64*p^2*a by positivity)]

theorem above_three (p a : ℝ) (hp : 0 < p) (ha : 0 < a) :
    3 < exponent p a := by
  unfold exponent
  have h : 0 < 64*p^2*a := by positivity
  nlinarith [Real.sqrt_nonneg (1+64*p^2*a),
             Real.sq_sqrt (show 0 ≤ 1+64*p^2*a by positivity)]

theorem strict_order (p a b : ℝ) (hp : 0 < p) (ha : 0 ≤ a) (hab : a < b) :
    exponent p a < exponent p b := by
  have hb := ha.trans hab.le
  have h := mul_lt_mul_of_pos_left hab (show 0 < 64*p^2 by positivity)
  unfold exponent
  nlinarith [Real.sqrt_nonneg (1+64*p^2*a), Real.sqrt_nonneg (1+64*p^2*b),
             Real.sq_sqrt (show 0 ≤ 1+64*p^2*a by positivity),
             Real.sq_sqrt (show 0 ≤ 1+64*p^2*b by positivity)]

theorem transition_exact (p : ℝ) (hp : 0 < p) :
    exponent p (transition p) = 6 := by
  have h : 1+64*p^2*(15/(64*p^2)) = (4 : ℝ)^2 := by field_simp; ring
  unfold exponent transition
  rw [h, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
  norm_num

theorem below_transition (p a : ℝ) (hp : 0 < p) (ha : 0 < a) :
    exponent p a < 6 ↔ a < transition p := by
  rw [← transition_exact p hp]
  constructor
  · intro h
    rcases lt_trichotomy a (transition p) with h' | h' | h'
    · exact h'
    · exact False.elim ((ne_of_lt h) (congrArg (exponent p) h'))
    · exact False.elim (lt_asymm h (strict_order p _ _ hp
        (by unfold transition; positivity) h'))
  · exact strict_order p _ _ hp ha.le

theorem contact_loss (p a : ℝ) :
    3-exponent p a/2 = 2-Real.sqrt (1+64*p^2*a)/2 := by
  unfold exponent
  ring

theorem small_strength (p a : ℝ) (hp : 0 < p) (ha : 0 < a) :
    exponent p a - 3 < 32*p^2*a := by
  have h := above_three p a hp ha
  nlinarith [root_relation p a ha.le, sq_pos_of_ne_zero
    (sub_ne_zero.mpr (ne_of_gt h))]

theorem tail_threshold (p v g : ℝ) (hp : 0 < p) (hg : 0 < g) :
    3*v^2/g^3*transition p = 45*v^2/(64*p^2*g^3) := by
  unfold transition
  field_simp
  ring

end Root

#print axioms split_exponential
#print axioms rate_squeeze
#print axioms transfer_limit
#print axioms mesh_gradient
#print axioms ring_difference
#print axioms cutoff_contraction
#print axioms potential_rescale
#print axioms ground_function
#print axioms square_generator
#print axioms indicial
#print axioms denom_pos
#print axioms compose_denom
#print axioms compose_tilt
#print axioms laplace_generator
#print axioms pair_transform
#print axioms gamma_balance
#print axioms root_relation
#print axioms above_three
#print axioms strict_order
#print axioms transition_exact
#print axioms below_transition
#print axioms contact_loss
#print axioms small_strength
#print axioms tail_threshold

end ExactExponent
