import Std

/-!
# Final comparison for the three-dimensional amplitude

Lean 4.22.0, standard library only. The scalar type may be any linearly
ordered field. Decimal endpoints are written as integer inequalities with
positive denominators cleared. All analytic and numerical inputs to the
comparison are explicit hypotheses of `separation`.

No integration, probabilistic limit, or run of Arb is certified here.
-/

namespace AB.Bounds
open Lean.Grind
open OrderedRing

variable {R : Type} [Field R] [LinearOrder R] [OrderedRing R]

/-- Fixed quadratic test of Appendix A, with denominators cleared. -/
theorem conditional_bound (p J M H w w₂ A : R)
    (pl : 314159 ≤ 100000 * p) (pu : 100000 * p ≤ 314160)
    (hj : 83768 ≤ 100000 * J) (hm : 589 ≤ 1000 * M) (hh : 1628 ≤ 10000 * H)
    (hw : 1000 * w ≤ 11578) (hw₂ : 1000 * w₂ ≤ 9317)
    (projection : 167520000 * J - 8376^2 + 6 * (2540000 * M - 254^2 * w)
      + 10 * (870000 * H - 87^2 * w₂) ≤ 100000000 * p * A) :
    2399 < 10000 * A := by
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (show 0 < p by grind)).mp
  grind

/-- For μ = √(2/π), the indicated upper bound for π suffices. -/
theorem mu_lower (p μ : R) (pu : 100000 * p ≤ 314160)
    (hm : 0 ≤ μ) (hsq : p * μ^2 = 2) : 79788 < 100000 * μ := by
  apply LinearOrder.lt_of_not_le
  intro h
  have cap := mul_le_mul_of_nonneg_right h hm
  have pcap := mul_le_mul_of_nonneg_right pu (sq_nonneg (a := μ))
  grind

/-- Four norms in a single projection Q from (59) and (62). -/
structure Part (R : Type) where
  b : R
  y : R
  d : R
  e : R

def Part.loss (u : Part R) : R := u.d * u.y + u.e * u.b + u.b * u.y

/-- The squared norms use units 10⁻⁶, the sign residuals use units 10⁻⁵. -/
def Part.caps (u : Part R) (B Y D E : R) : Prop :=
  0 ≤ u.b ∧ 0 ≤ u.y ∧ 0 ≤ u.d ∧ 0 ≤ u.e ∧
  1000000 * u.b^2 < B ∧ 1000000 * u.y^2 < Y ∧
  100000 * u.d < D ∧ 100000 * u.e < E

private theorem root_cap {x T C : R} (hx : 0 ≤ x)
    (h : 1000000 * x^2 < T) (hC : 0 ≤ C) (hT : 1000000 * T ≤ C*C) :
    1000000 * x < C := by
  apply LinearOrder.lt_of_not_le
  intro hc
  have hx' := mul_le_mul_of_nonneg_right hc hx
  have hc' := mul_le_mul_of_nonneg_right hc hC
  grind

private theorem product_cap {x y X Y : R} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : 1000000 * x < X) (hY : 1000000 * y < Y) :
    1000000000000 * (x * y) ≤ X * Y := by
  have h₁ := mul_le_mul_of_nonneg_right (Preorder.le_of_lt hX) hy
  have h₂ := mul_le_mul_of_nonneg_left (Preorder.le_of_lt hY) (show 0 ≤ X by grind)
  grind

private theorem part_cap {u : Part R} {B Y D E : R} (h : u.caps B Y D E)
    (β η : R) (hb₀ : 0 ≤ β) (hy₀ : 0 ≤ η)
    (hb' : 1000000 * B ≤ β * β) (hy' : 1000000 * Y ≤ η * η) :
    1000000000000 * u.loss ≤ 10 * D * η + 10 * E * β + β * η := by
  obtain ⟨b₀, y₀, d₀, e₀, hb, hy, hd, he⟩ := h
  have b := root_cap b₀ hb hb₀ hb'
  have y := root_cap y₀ hy hy₀ hy'
  have dy := product_cap d₀ y₀ (show 1000000 * u.d < 10 * D by grind) y
  have eb := product_cap e₀ b₀ (show 1000000 * u.e < 10 * E by grind) b
  have by' := product_cap b₀ y₀ b y
  unfold Part.loss
  grind

/-- Steps (59)–(62), keeping the two projections separate. -/
theorem tail_bound {u v : Part R} (μ : R)
    (hμ : 79788 < 100000 * μ)
    (hu : u.caps 20 823 2221 12076)
    (hv : v.caps 903 59 25200 5214) :
    100000 * (u.loss + v.loss) < 633 * μ := by
  have hu' := part_cap hu 4473 28688 (by grind) (by grind) (by grind) (by grind)
  have hv' := part_cap hv 30050 7682 (by grind) (by grind) (by grind) (by grind)
  grind

/-- Both directions of the Chebyshev error estimate with ρ = 5/4. -/
def GaussError (quad raw : R) : Prop :=
  5^464 * (quad - raw) ≤ 8 * 10^34 * 5 * 4^464 ∧
  5^464 * (raw - quad) ≤ 8 * 10^34 * 5 * 4^464

theorem error_bound {quad raw : R} (h : GaussError quad raw) :
    1000000000 * (quad - raw) < 1 ∧ 1000000000 * (raw - quad) < 1 := by
  unfold GaussError at h
  grind

/-- Equation (63). The two-dimensional integral alone has the prefactor 2/π. -/
theorem finite_bound {p quad raw shift : R}
    (pl : 314159 ≤ 100000 * p) (pu : 100000 * p ≤ 314160)
    (hl : -47475537 ≤ 1000000000 * quad) (hu : 1000000000 * quad ≤ -47475536)
    (err : GaussError quad raw)
    (sl : -32076365 ≤ 1000000000 * shift) (su : 1000000000 * shift ≤ -32076364) :
    -62301 < 1000000 * (2 * raw / p + shift) ∧
    1000000 * (2 * raw / p + shift) < -62300 := by
  obtain ⟨lo, hi⟩ := error_bound err
  have lower : -3022390 < 100000000 * (2 * raw / p) := by
    rw [Field.div_eq_mul_inv, ← Semiring.mul_assoc,
      Field.IsOrdered.lt_mul_inv_iff_mul_lt _ _ (show 0 < p by grind)]
    grind
  have upper : 100000000 * (2 * raw / p) < -3022379 := by
    rw [Field.div_eq_mul_inv, ← Semiring.mul_assoc,
      Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ (show 0 < p by grind)]
    grind
  grind

/-- Both sides of the sign-projection error in (62). -/
theorem mixed_bound {μ B finite loss : R} (hμ : 0 < μ)
    (hf : -62301 < 1000000 * finite ∧ 1000000 * finite < -62300)
    (ht : 100000 * loss < 633 * μ)
    (hc : μ * (finite - B) ≤ loss ∧ μ * (B - finite) ≤ loss) :
    -687 < 10000 * B ∧ 10000 * B < -559 := by
  have lo : 100000 * (finite - B) < 633 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hμ).mp
    grind
  have hi : 100000 * (B - finite) < 633 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hμ).mp
    grind
  grind

/-- Appendix B.4, conditional variance after the three orthogonal deductions. -/
theorem conditional_upper (p J trace radial grad hess A : R)
    (pl : 314159 ≤ 100000 * p) (hj : 0 ≤ J) (hu : 10000 * J ≤ 8384)
    (ht : 10000 * trace ≤ 2395) (hr : 16888 ≤ 100000 * radial)
    (hg : 590 ≤ 100000 * grad) (he : 261 ≤ 100000 * hess)
    (slice : A ≤ J^2 / p + (trace - radial - grad - hess) / 2) :
    10000 * A < 2549 := by
  have sq := mul_le_mul_of_nonneg_left hu hj
  have scalar : 100000 * (J^2/p) < 22375 := by
    rw [Field.div_eq_mul_inv, ← Semiring.mul_assoc,
      Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ (show 0 < p by grind)]
    grind
  have rest : 100000 * ((trace - radial - grad - hess) / 2) < 3107 := by
    rw [Field.div_eq_mul_inv, ← Semiring.mul_assoc,
      Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ (show (0 : R) < 2 by grind)]
    grind
  grind

/-- Combine the explicit analytic and numerical inputs for the amplitude comparison theorem. -/
theorem separation (p μ J M H w w₂ A B κ quad raw shift trace radial grad hess : R) (u v : Part R)
    (pl : 314159 ≤ 100000 * p) (pu : 100000 * p ≤ 314160)
    (hm₀ : 0 ≤ μ) (hm₂ : p * μ^2 = 2)
    (hj' : 10000 * J ≤ 8384)
    (hj : 83768 ≤ 100000 * J) (hm : 589 ≤ 1000 * M) (hh : 1628 ≤ 10000 * H)
    (hw : 1000 * w ≤ 11578) (hw₂ : 1000 * w₂ ≤ 9317)
    (projection : 167520000 * J - 8376^2 + 6 * (2540000 * M - 254^2 * w)
      + 10 * (870000 * H - 87^2 * w₂) ≤ 100000000 * p * A)
    (htr : 10000 * trace ≤ 2395) (hrad : 16888 ≤ 100000 * radial)
    (hg : 590 ≤ 100000 * grad) (he : 261 ≤ 100000 * hess)
    (slice : A ≤ J^2 / p + (trace - radial - grad - hess) / 2)
    (hu : u.caps 20 823 2221 12076)
    (hv : v.caps 903 59 25200 5214)
    (hl : -47475537 ≤ 1000000000 * quad) (hq : 1000000000 * quad ≤ -47475536)
    (err : GaussError quad raw)
    (sl : -32076365 ≤ 1000000000 * shift) (su : 1000000000 * shift ≤ -32076364)
    (hc : μ * (2 * raw / p + shift - B) ≤ u.loss + v.loss ∧
          μ * (B - (2 * raw / p + shift)) ≤ u.loss + v.loss)
    (hk : κ = A + B) :
    2399/10000 < A ∧ A < 2549/10000 ∧ -687/10000 < B ∧ B < -559/10000 ∧
    1712/10000 < κ ∧ κ < 199/1000 ∧ 5/32 < κ := by
  have ha := conditional_bound p J M H w w₂ A pl pu hj hm hh hw hw₂ projection
  have ha' := conditional_upper p J trace radial grad hess A pl (by grind) hj' htr hrad hg he slice
  have hμ := mu_lower p μ pu hm₀ hm₂
  have ht := tail_bound μ hμ hu hv
  have hf := finite_bound pl pu hl hq err sl su
  have hb := mixed_bound (show 0 < μ by grind) hf ht hc
  grind

#print axioms conditional_upper
#print axioms conditional_bound
#print axioms mu_lower
#print axioms tail_bound
#print axioms error_bound
#print axioms finite_bound
#print axioms mixed_bound
#print axioms separation


/-- In (48), a and b are the nonnegative square roots of 1+r and 1−r.
    Set t=r², u=2−a−b and v=1−ab. -/
private theorem inner_roots {r a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha₂ : a^2 = 1 + r) (hb₂ : b^2 = 1 - r) :
    let t := r^2
    let u := 2 - a - b
    let v := 1 - a*b
    0 ≤ u ∧ u ≤ v ∧ v ≤ t ∧ 2*v = t + v^2 ∧ 4*u = 2*v + u^2 := by
  have ab := mul_nonneg ha hb
  have hs := sq_nonneg (a := a-b)
  have hm := sq_nonneg (a := 1-a*b)
  have ht := sq_nonneg (a := 2-a-b)
  have id : 2 * (1 - a*b) = r^2 + (1 - a*b)^2 := by grind
  have id' : 4 * (2-a-b) = 2 * (1-a*b) + (2-a-b)^2 := by grind
  have v₀ : 0 ≤ 1 - a*b := by grind
  have u₀ : 0 ≤ 2 - a - b := by grind
  have ht' := mul_le_mul_of_nonneg_right (show 1 - a*b ≤ 1 by grind) v₀
  have hu' := mul_le_mul_of_nonneg_right (show 2 - a - b ≤ 2 by grind) u₀
  grind

private theorem square_cap {u t : R} (h₀ : 0 ≤ u) (h : u ≤ t) :
    u^2 ≤ t^2 := by
  have h' := mul_le_mul_of_nonneg_left h h₀
  have h'' := mul_le_mul_of_nonneg_left h (show 0 ≤ t by grind)
  grind

/-- The exact cancellation t * (y²−1) = u²+v² gives coarse bounds
    0 ≤ y²−1 ≤ 2t and 0 ≤ y−1 ≤ t for the outer square root. -/
private theorem outer_root {u v t y : R} (ht : 0 < t) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (huv : u ≤ v) (hvt : v ≤ t)
    (hv₂ : 2*v = t + v^2) (hu₂ : 4*u = 2*v + u^2)
    (hy₂ : t*y^2 = 4*u) :
    0 ≤ y - 1 ∧ y - 1 ≤ t ∧ 4*u ≤ t + 2*t^2 ∧ 2*v ≤ t + t^2 := by
  have vu := square_cap hu (show u ≤ t by grind)
  have vv := square_cap (show 0 ≤ v by grind) hvt
  have pu := sq_nonneg (a := u)
  have pv := sq_nonneg (a := v)
  have yl : 1 ≤ y^2 := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left ht).mp
    grind
  have yu : y^2 ≤ 1 + 2*t := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left ht).mp
    grind
  have y₀ : 0 ≤ y - 1 := by
    apply LinearOrder.le_of_not_lt
    intro he
    have hz := mul_le_mul_of_nonneg_left (show y ≤ 1 by grind) hy
    grind
  have sq := sq_nonneg (a := y-1)
  grind

private theorem square_errors {u v t : R} (ht : 0 < t)
    (hu : 0 ≤ u) (huv : u ≤ v) (hvt : v ≤ t)
    (hv₂ : 2*v = t + v^2) (hu₂ : 4*u = 2*v + u^2)
    (bu : 4*u ≤ t + 2*t^2) (bv : 2*v ≤ t + t^2) :
    5*t^2 ≤ 16*(u^2 + v^2) ∧ 16*(u^2 + v^2) ≤ 5*t^2 + 22*t^3 := by
  have pu := sq_nonneg (a := u)
  have pv := sq_nonneg (a := v)
  have pt := sq_nonneg (a := t)
  have vu := mul_nonneg (show 0 ≤ 4*u-t by grind) (show 0 ≤ 4*u+t by grind)
  have vv := mul_nonneg (show 0 ≤ 2*v-t by grind) (show 0 ≤ 2*v+t by grind)
  have ue := mul_le_mul_of_nonneg_right (show 4*u-t ≤ 2*t^2 by grind)
    (show 0 ≤ 4*u+t by grind)
  have ve := mul_le_mul_of_nonneg_right (show 2*v-t ≤ t^2 by grind)
    (show 0 ≤ 2*v+t by grind)
  have ut := mul_le_mul_of_nonneg_left (show 4*u+t ≤ 5*t by grind) pt
  have vt := mul_le_mul_of_nonneg_left (show 2*v+t ≤ 3*t by grind) pt
  grind

private theorem root_expansion {u v t y : R} (ht : 0 < t) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (huv : u ≤ v) (hvt : v ≤ t)
    (hv₂ : 2*v = t + v^2) (hu₂ : 4*u = 2*v + u^2)
    (hy₂ : t*y^2 = 4*u) :
    5 - 32*t < 32*((y-1)/t) ∧ 32*((y-1)/t) < 5 + 32*t := by
  obtain ⟨ye, yt, bu, bv⟩ := outer_root ht hy hu huv hvt hv₂ hu₂ hy₂
  obtain ⟨lo, hi⟩ := square_errors ht hu huv hvt hv₂ hu₂ bu bv
  have low : 5*t ≤ 16*(y^2-1) := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left ht).mp
    grind
  have high : 16*(y^2-1) ≤ 5*t + 22*t^2 := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left ht).mp
    grind
  have epos := sq_nonneg (a := y-1)
  have ecap := square_cap ye yt
  have tsq := sq_pos (Preorder.ne_of_gt ht)
  rw [Field.div_eq_mul_inv, ← Semiring.mul_assoc,
    Field.IsOrdered.lt_mul_inv_iff_mul_lt _ _ ht,
    Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ ht]
  grind

/-- An algebraic Taylor bound for (48). No differentiability or Taylor
    hypothesis is assumed. y is the full normalized Lee–Cardy expression. -/
theorem lee_cardy_remainder {r a b y : R} (hr : 0 < r^2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y)
    (ha₂ : a^2 = 1 + r) (hb₂ : b^2 = 1 - r)
    (hy₂ : r^2 * y^2 = 4 * (2-a-b)) :
    5/32 - r^2 < (y-1)/r^2 ∧ (y-1)/r^2 < 5/32 + r^2 := by
  obtain ⟨hu, huv, hvt, hv₂, hu₂⟩ := inner_roots ha hb ha₂ hb₂
  have both := root_expansion hr hy hu huv hvt hv₂ hu₂ hy₂
  grind
#print axioms lee_cardy_remainder

/-- Arithmetic margin for the quantitative comparison. -/
theorem witness_margin :
    (1712 : R)/10000 - 5/32 - 1/1000 - 1/100000 > 1/500 := by
  grind

/-- x and y denote the two normalized amplitudes at contrast r. -/
theorem witness {r x y κ : R} (hr : 0 < r^2)
    (hk : 1712/10000 < κ)
    (hx : κ - 1/1000 ≤ (x-1)/r^2)
    (hy : (y-1)/r^2 ≤ 5/32 + 1/100000) :
    1/500 < (x-y)/r^2 ∧ r^2/500 < x-y := by
  have margin := witness_margin (R := R)
  have diff : (x-y)/r^2 = (x-1)/r^2 - (y-1)/r^2 := by
    simp only [Field.div_eq_mul_inv]
    grind
  have gap : 1/500 < (x-y)/r^2 := by grind
  refine ⟨gap, ?_⟩
  have lower : (1/500)*r^2 < x-y := by
    rw [← Field.IsOrdered.lt_mul_inv_iff_mul_lt _ _ hr, ← Field.div_eq_mul_inv]
    exact gap
  simp only [Field.div_eq_mul_inv] at lower ⊢
  grind

/-- The upper remainder estimate for (48) is automatic for r² ≤ 10⁻⁵.
    The remainder estimate for x remains an explicit analytic input. -/
theorem witness_from_roots {r x y κ a b : R} (hr : 0 < r^2)
    (small : 100000 * r^2 ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y)
    (ha₂ : a^2 = 1 + r) (hb₂ : b^2 = 1 - r)
    (hy₂ : r^2 * y^2 = 4 * (2-a-b))
    (hk : 1712/10000 < κ) (hx : κ - 1/1000 ≤ (x-1)/r^2) :
    1/500 < (x-y)/r^2 ∧ r^2/500 < x-y := by
  have rem := lee_cardy_remainder hr ha hb hy ha₂ hb₂ hy₂
  exact witness hr hk hx (by grind)

#print axioms witness_margin
#print axioms witness
#print axioms witness_from_roots

/-- The lower half of a little-o estimate for x and the defining equations
    for (48) imply a strict comparison on a right neighborhood of zero. -/
theorem eventual_witness {x y : R → R} {κ : R} (hk : 1712/10000 < κ)
    (hx : ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧
      ∀ r : R, 0 < r → r < δ → κ - ε ≤ (x r - 1)/r^2)
    (hy : ∀ r : R, 0 < r → r < 1 → ∃ a b : R,
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ y r ∧ a^2 = 1+r ∧ b^2 = 1-r ∧
      r^2 * (y r)^2 = 4 * (2-a-b)) :
    ∃ δ : R, 0 < δ ∧ ∀ r : R, 0 < r → r < δ → r^2/500 < x r - y r := by
  obtain ⟨δ, hδ, h⟩ := hx (1/1000) (by grind)
  have pick : ∃ d : R, 0 < d ∧ d ≤ δ ∧ 1000 * d ≤ 1 := by
    rcases LinearOrder.trichotomy δ (1/1000) with lt | eq | gt
    · exact ⟨δ, by grind⟩
    · exact ⟨δ, by grind⟩
    · exact ⟨1/1000, by grind⟩
  obtain ⟨d, hd, hdδ, hd₀⟩ := pick
  refine ⟨d, hd, ?_⟩
  intro r hr hrd
  have r₁ : r < 1 := by grind
  have rδ : r < δ := by grind
  have rs := mul_le_mul_of_nonneg_left (show 1000*r ≤ 1 by grind) (Preorder.le_of_lt hr)
  have rs' : 100000*r^2 ≤ 1 := by grind
  obtain ⟨a, b, ha, hb, hpos, ha₂, hb₂, heq⟩ := hy r hr r₁
  exact (witness_from_roots (sq_pos (Preorder.ne_of_gt hr)) rs' ha hb hpos
    ha₂ hb₂ heq hk (h r hr rδ)).2

/-- Translate the gap using (49), where z = (D_A−D_B)c₃(D̄,D̄). -/
theorem heat_step_gap {r x y z m m₀ : R}
    (hz : 0 < z) (hm : m = 4*z*x) (hm₀ : m₀ = z*y)
    (gap : r^2/500 < x-y) (hr : 0 < r^2) :
    4*m₀ + z*r^2/125 < m ∧ 4*m₀ < m := by
  have hg : r^2 < 500 * (x-y) := by
    rw [Field.div_eq_mul_inv, Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ (show (0:R) < 500 by grind)] at gap
    grind
  have key := mul_lt_mul_of_pos_left hg hz
  have pos := mul_pos hz hr
  have cap : z*r^2/125 < m - 4*m₀ := by
    rw [Field.div_eq_mul_inv, Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ (show (0:R) < 125 by grind)]
    grind
  grind

#print axioms eventual_witness
#print axioms heat_step_gap
end AB.Bounds
