import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Scalar implications used by Slow-Endpoint.tex.
   These lemmas do not assert the analytic hypotheses or stopping estimates. -/
namespace SlowEndpoint

theorem clock_lower {s t a l : ℝ} (hs : a ≤ s) (ht : s ≤ t) (hl : 0 ≤ l) :
    a ≤ s+l*(t-s) := by
  linarith [mul_nonneg hl (sub_nonneg.mpr ht)]

theorem clock_upper {s t l : ℝ} (ht : s ≤ t) (hl : l ≤ 1) :
    s+l*(t-s) ≤ t := by
  linarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht)]

theorem clock_lag {a s t h l : ℝ} (hs : 0 ≤ s) (hh : s ≤ a+h) (hl : 0 ≤ l) :
    s+l*(t-s)-a ≤ h+l*t := by
  linarith [mul_nonneg hl hs]

theorem resolvent_fast (l f n u v : ℝ) (hn : n=f+u-v) :
    (1-l)*f = f-l*n+l*(u-v) := by
  rw [hn]
  ring

theorem slow_identity (f n v u h : ℝ) (he : v-u = h*(f-n)) :
    h*n=h*f+u-v := by linarith

theorem integrated_contact (t x y p q : ℝ) (h : t=x-y+p-q)
    (hy : 0 ≤ y) (hq : 0 ≤ q) : t ≤ x+p := by linarith

theorem history_nonnegative {u old v prior c h : ℝ} (hv : u=v-c)
    (ho : old=prior-h) (hc : c=0) (hh : 0 ≤ h) :
    v-prior ≤ u-old := by linarith

theorem earlier_domination {now past : ℝ} (h : 0 ≤ now) (hs : now ≤ past)
    (hp : past = 0) : now = 0 := by linarith

theorem room_for_small_scale (d b : ℝ) (he : b=1-d/4) :
    4*b+d-4=0 ∧ 2*b-2+d=d/2 ∧ 2*b-2= -d/2 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem short_times {b : ℝ} (hb : (1:ℝ)/4 ≤ b) :
    (3:ℝ)/2-16*b < -(3:ℝ)/2 := by linarith

theorem vanishing_moment {a : ℝ} (ha : a ≤ (3:ℝ)/4) :
    0 < 1-a*8/7 := by linarith

theorem heat_comparison (x y z : ℝ) :
    (y-z)^2 ≤ 2*(x-z)^2+2*(x-y)^2 := by
  nlinarith [sq_nonneg (2*x-y-z)]

theorem plateau_exact {u v h p : ℝ} (h1 : p=u) (h2 : p+h ≤ v)
    (h3 : v-u ≤ h) : v-u=h := by linarith

theorem plateau_loss {x y u : ℝ} (h : y≤x-u) : u≤x-y := by linarith

theorem retained_integral {a b d t : ℝ} (h : t≤a+b+d)
    (ha : a≤t/4) (hb : b≤t/4) : t/2 ≤ d := by linarith

theorem count_scale (j : ℝ) :
    j^2/2-(j-1)^2/2=j-1/2 := by ring

theorem box_mass_exponent (d e : ℝ) : (d/2+e/2)-(d/2+e)= -e/2 := by ring

theorem modulus_exponents :
    (1:ℝ)/32-1/4*(1/4)= -(1:ℝ)/32 ∧
    (1:ℝ)/32*(1/32)=1/1024 := by constructor <;> norm_num

theorem increment_floor {old new d : ℝ} (ha : old≤d/2+d/8)
    (hb : d-d/8≤new) : d/4≤new-old := by linarith

theorem grid_nonnegative {h v x : ℝ} (he : v=max h x) : 0 ≤ v-x := by
  rw [he]
  exact sub_nonneg.mpr (le_max_right _ _)

theorem grid_complementarity {h z x : ℝ} (hz : h ≤ z) (ht : z ≤ max h x) :
    (max h x-x)*(z-h)=0 := by
  by_cases hx : h ≤ x
  · rw [max_eq_right hx]
    ring
  · rw [max_eq_left (le_of_not_ge hx)] at ht
    rw [le_antisymm ht hz]
    ring

theorem loss_controls {u v y h : ℝ} (hs : v=y-h) (h1 : y≤u)
    (h2 : 0 ≤ h) : v≤u := by linarith

end SlowEndpoint

#print axioms SlowEndpoint.clock_lower
#print axioms SlowEndpoint.clock_upper
#print axioms SlowEndpoint.clock_lag
#print axioms SlowEndpoint.resolvent_fast
#print axioms SlowEndpoint.slow_identity
#print axioms SlowEndpoint.integrated_contact
#print axioms SlowEndpoint.history_nonnegative
#print axioms SlowEndpoint.earlier_domination
#print axioms SlowEndpoint.room_for_small_scale
#print axioms SlowEndpoint.short_times
#print axioms SlowEndpoint.vanishing_moment
#print axioms SlowEndpoint.heat_comparison
#print axioms SlowEndpoint.plateau_exact
#print axioms SlowEndpoint.plateau_loss
#print axioms SlowEndpoint.retained_integral
#print axioms SlowEndpoint.count_scale
#print axioms SlowEndpoint.box_mass_exponent
#print axioms SlowEndpoint.modulus_exponents
#print axioms SlowEndpoint.increment_floor
#print axioms SlowEndpoint.grid_nonnegative
#print axioms SlowEndpoint.grid_complementarity
#print axioms SlowEndpoint.loss_controls
