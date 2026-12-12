import PseudoRiemannian.Matter.EnergyConditions.PenroseDirections
import PseudoRiemannian.Matter.EnergyConditions.PenroseOrientation
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Normalized future null normals of a spacelike two-plane -/

namespace PseudoRiemannian.Penrose

open Set
open scoped Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {g : MetricField 4} {x : V} {e : OrthonormalCoframe 3 g (-1)}

/-- Coordinate representative of a normalized normal vector. The normalizer
may have a tangential component. -/
abbrev NormalizedNull (g : MetricField 4) (x : V) (e : OrthonormalCoframe 3 g (-1))
    (E : Fin 2 → V) (T : V) :=
  { v : V // g.IsNull x v ∧ e.IsFutureDirected x v ∧
    (∀ i, g.inner x v (E i) = 0) ∧ g.inner x v T = -1 }

private theorem addL (a b c : V) :
    g.inner x (a + b) c = g.inner x a c + g.inner x b c :=
  g.inner_add_left x a b c

private theorem addR (a b c : V) :
    g.inner x a (b + c) = g.inner x a b + g.inner x a c :=
  g.inner_add_right x a b c

private theorem smulL (r : ℝ) (a b : V) :
    g.inner x (r • a) b = r * g.inner x a b :=
  g.inner_smul_left x r a b

private theorem smulR (r : ℝ) (a b : V) :
    g.inner x a (r • b) = r * g.inner x a b :=
  g.inner_smul_right x r a b

private theorem subL (a b c : V) :
    g.inner x (a - b) c = g.inner x a c - g.inner x b c := by
  rw [sub_eq_add_neg a b, addL, ← neg_one_smul ℝ b, smulL]
  ring

private theorem subR (a b c : V) :
    g.inner x a (b - c) = g.inner x a b - g.inner x a c := by
  rw [sub_eq_add_neg b c, addR, ← neg_one_smul ℝ c, smulR]
  ring

namespace NormalizedNull

variable {E : Fin 2 → V} {T v w : V}

/-- Every future null ray has a normalized representative. -/
noncomputable def ofVector (hx : x ∈ g.domain) (ht : g.IsTimelike x T)
    (htf : e.IsFutureDirected x T) (hn : g.IsNull x v) (hf : e.IsFutureDirected x v)
    (hE : ∀ i, g.inner x v (E i) = 0) : NormalizedNull g x e E T := by
  have hp := (SplitAtlas.null_future_iff_inner_neg e hx hn hf.ne_zero ht htf).mp hf
  let c := (-g.inner x v T)⁻¹
  have hc : 0 < c := inv_pos.mpr (neg_pos.mpr hp)
  refine ⟨c • v, ?_, hf.smul hc, ?_, ?_⟩
  · simp only [MetricField.IsNull, smulL, smulR, mul_zero,
      show g.inner x v v = 0 from hn]
  · intro i
    simp [smulL, hE i]
  · rw [smulL]
    dsimp [c]
    field_simp [hp.ne]

/-- Parallel normalized representatives coincide, and the scaling factor is one. -/
theorem eq_of_smul (a b : NormalizedNull g x e E T) {r : ℝ}
    (h : a.val = r • b.val) : a = b ∧ r = 1 := by
  have hr := a.property.2.2.2
  rw [h, smulL, b.property.2.2.2] at hr
  have hr' : r = 1 := by linarith
  exact ⟨Subtype.ext (by simpa [hr'] using h), hr'⟩

/-- Normalization is constant along positive rays. -/
theorem ofVector_eq_of_smul (hx : x ∈ g.domain) (ht : g.IsTimelike x T)
    (htf : e.IsFutureDirected x T) (hn : g.IsNull x v) (hf : e.IsFutureDirected x v)
    (hE : ∀ i, g.inner x v (E i) = 0) (hn' : g.IsNull x w)
    (hf' : e.IsFutureDirected x w) (hE' : ∀ i, g.inner x w (E i) = 0)
    (r : ℝ) (hr : 0 < r) (h : v = r • w) :
    ofVector hx ht htf hn hf hE = ofVector hx ht htf hn' hf' hE' := by
  apply Subtype.ext
  change (-g.inner x v T)⁻¹ • v = (-g.inner x w T)⁻¹ • w
  rw [h, smulL, smul_smul, ← mul_neg, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hr.ne', mul_one]

/-- Normalizing to a second observer gives a canonical change of fibre. -/
noncomputable def changeNormalizer {U : V} (hx : x ∈ g.domain)
    (ht : g.IsTimelike x T) (htf : e.IsFutureDirected x T)
    (hu : g.IsTimelike x U) (huf : e.IsFutureDirected x U) :
    NormalizedNull g x e E T ≃ NormalizedNull g x e E U where
  toFun a := ofVector hx hu huf a.property.1 a.property.2.1 a.property.2.2.1
  invFun b := ofVector hx ht htf b.property.1 b.property.2.1 b.property.2.2.1
  left_inv a := (eq_of_smul _ a (r := _ * _) (smul_smul _ _ _)).1
  right_inv b := (eq_of_smul _ b (r := _ * _) (smul_smul _ _ _)).1

/-- Two transverse normalized normals exhaust the fibre. -/
theorem eq_or_eq (hx : x ∈ g.domain)
    (hE : ∀ i j, g.inner x (E i) (E j) = if i = j then 1 else 0)
    (a b : NormalizedNull g x e E T) (hab : g.inner x a.val b.val ≠ 0)
    (z : NormalizedNull g x e E T) : z = a ∨ z = b := by
  rcases screen_dichotomy hx a.val b.val E a.property.1 b.property.1 hab
    a.property.2.2.1 b.property.2.2.1 hE z.property.1 z.property.2.2.1 with h | h
  · obtain ⟨r, _, hr⟩ := parallel_null e hx z.property.1 a.property.1 z.property.2.1
      a.property.2.1 h
    exact Or.inl (eq_of_smul z a hr).1
  · obtain ⟨r, _, hr⟩ := parallel_null e hx z.property.1 b.property.1 z.property.2.1
      b.property.2.1 h
    exact Or.inr (eq_of_smul z b hr).1

private theorem normal_subspace_vector (E : Fin 2 → V) (u : V) :
    ∃ q : V, q ≠ 0 ∧ g.inner x q u = 0 ∧ ∀ i, g.inner x q (E i) = 0 := by
  let F : V →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v => Fin.cases (g.inner x v u) (fun i => g.inner x v (E i))
      map_add' := fun v w => by
        ext i
        cases i using Fin.cases <;> simp [addL]
      map_smul' := fun r v => by
        ext i
        cases i using Fin.cases <;> simp [smulL] }
  have hker : LinearMap.ker F ≠ ⊥ := by
    intro h
    have hinj := LinearMap.ker_eq_bot.mp h
    have hd := LinearMap.finrank_le_finrank_of_injective hinj
    simp at hd
  obtain ⟨q, hq, hqne⟩ := (Submodule.ne_bot_iff _).mp hker
  have hF : F q = 0 := LinearMap.mem_ker.mp hq
  have hqu : g.inner x q u = 0 := congrFun hF 0
  have hqE (i : Fin 2) : g.inner x q (E i) = 0 := congrFun hF i.succ
  exact ⟨q, hqne, hqu, hqE⟩

private noncomputable def normalProjection (E : Fin 2 → V) (u : V) : V :=
  u - ∑ i, g.inner x u (E i) • E i

private theorem projection_normal (hE : ∀ i j,
    g.inner x (E i) (E j) = if i = j then 1 else 0) (u : V) (j : Fin 2) :
    g.inner x (normalProjection (g := g) (x := x) E u) (E j) = 0 := by
  unfold normalProjection
  rw [subL, Fin.sum_univ_two, addL, smulL, smulL, hE, hE]
  fin_cases j <;> simp

private theorem projection_timelike (hE : ∀ i j,
    g.inner x (E i) (E j) = if i = j then 1 else 0) {u : V}
    (hu : g.inner x u u < 0) (hx : x ∈ g.domain) :
    g.inner x (normalProjection (g := g) (x := x) E u)
      (normalProjection (g := g) (x := x) E u) < 0 := by
  let t := normalProjection (g := g) (x := x) E u
  have ht0 : g.inner x t (∑ i, g.inner x u (E i) • E i) = 0 := by
    simp only [Fin.sum_univ_two, addR, smulR, projection_normal hE u, t, mul_zero, add_zero]
  have htu : g.inner x t t = g.inner x t u := by
    calc
      g.inner x t t = g.inner x t u - g.inner x t (∑ i, g.inner x u (E i) • E i) := subR _ _ _
      _ = _ := by rw [ht0, sub_zero]
  change g.inner x t t < 0
  rw [htu, g.inner_symm hx t u]
  simp only [t, normalProjection, subR, Fin.sum_univ_two, addR, smulR]
  exact sub_neg.mpr (hu.trans_le (add_nonneg
    (mul_self_nonneg (g.inner x u (E 0))) (mul_self_nonneg (g.inner x u (E 1)))))

private theorem frame_orthogonal_spacelike (e : OrthonormalCoframe 3 g (-1))
    (hx : x ∈ g.domain) {q : V} (hq : q ≠ 0)
    (htime : (∑ μ, e.coframe x 0 μ * q μ) = 0) : 0 < g.inner x q q := by
  have hnonneg : 0 ≤ g.inner x q q := by
    rw [e.inner_eq_frame hx, htime]
    simp only [neg_zero, zero_mul, zero_add]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact lt_of_le_of_ne hnonneg
    (fun h => SplitAtlas.null_time_ne_zero e hx h.symm hq htime)

private theorem frame_orthogonal_time (e : OrthonormalCoframe 3 g (-1))
    (hx : x ∈ g.domain) {q : V} (hqu : g.inner x q (fun μ => e.frame x μ 0) = 0) :
    ∑ μ, e.coframe x 0 μ * q μ = 0 := by
  have h := (g.inner_symm hx (fun μ => e.frame x μ 0) q).trans hqu
  exact neg_eq_zero.mp ((e.inner_frame_zero hx q).symm.trans h)

private theorem projection_pair_zero (hx : x ∈ g.domain) {u q : V}
    (hqu : g.inner x q u = 0) (hqE : ∀ i, g.inner x q (E i) = 0) :
    g.inner x (normalProjection (g := g) (x := x) E u) q = 0 := by
  rw [g.inner_symm hx (normalProjection (g := g) (x := x) E u) q]
  simp only [normalProjection, subR, addR, smulR, Fin.sum_univ_two, hqu, hqE, mul_zero,
    add_zero, sub_zero]

private theorem exists_projected_time (hx : x ∈ g.domain)
    (hE : ∀ i j, g.inner x (E i) (E j) = if i = j then 1 else 0) {u : V}
    (hu : g.inner x u u < 0) :
    ∃ t : V, g.inner x t t < 0 ∧ (∀ i, g.inner x t (E i) = 0) ∧
      ∀ q : V, g.inner x q u = 0 → (∀ i, g.inner x q (E i) = 0) → g.inner x t q = 0 :=
  ⟨normalProjection (g := g) (x := x) E u, projection_timelike hE hu hx,
    projection_normal hE u, fun _ hqu hqE => projection_pair_zero hx hqu hqE⟩

private theorem exists_normal_basis_of_time (hx : x ∈ g.domain)
    (hE : ∀ i j, g.inner x (E i) (E j) = if i = j then 1 else 0) {u : V}
    (hu : g.inner x u u < 0)
    (hspace : ∀ q : V, q ≠ 0 → g.inner x q u = 0 → 0 < g.inner x q q) :
    ∃ t q : V, g.inner x t t < 0 ∧ 0 < g.inner x q q ∧ g.inner x t q = 0 ∧
      (∀ i, g.inner x t (E i) = 0) ∧ (∀ i, g.inner x q (E i) = 0) := by
  obtain ⟨t, htt, htE, htq⟩ := exists_projected_time hx hE hu
  obtain ⟨q, hqne, hqu, hqE⟩ := normal_subspace_vector (g := g) (x := x) E u
  exact ⟨t, q, htt, hspace q hqne hqu, htq q hqu hqE, htE, hqE⟩

/-- A timelike vector and a spacelike vector orthogonal to it in the normal plane. -/
theorem exists_normal_basis (e : OrthonormalCoframe 3 g (-1)) (hx : x ∈ g.domain)
    (hE : ∀ i j, g.inner x (E i) (E j) = if i = j then 1 else 0) :
    ∃ t q : V, g.inner x t t < 0 ∧ 0 < g.inner x q q ∧ g.inner x t q = 0 ∧
      (∀ i, g.inner x t (E i) = 0) ∧ (∀ i, g.inner x q (E i) = 0) :=
  exists_normal_basis_of_time hx hE (e.frame_zero_isTimelike hx)
    (fun _ hqne hqu => frame_orthogonal_spacelike e hx hqne (frame_orthogonal_time e hx hqu))

/-- A normalized normal fibre has exactly two elements. The construction
uses only data at the given point. -/
theorem exists_pair (hx : x ∈ g.domain)
    (hE : ∀ i j, g.inner x (E i) (E j) = if i = j then 1 else 0)
    (ht : g.IsTimelike x T) (htf : e.IsFutureDirected x T) :
    ∃ a b : NormalizedNull g x e E T, a ≠ b ∧ ∀ z, z = a ∨ z = b := by
  obtain ⟨t, q, htt, hqq, htq, htE, hqE⟩ := exists_normal_basis e hx hE
  let c := Real.sqrt (-g.inner x t t / g.inner x q q)
  have hc : c ^ 2 = -g.inner x t t / g.inner x q q :=
    Real.sq_sqrt (div_nonneg (neg_nonneg.mpr htt.le) hqq.le)
  have hcq : c * (c * g.inner x q q) = -g.inner x t t := by
    rw [← mul_assoc, ← sq, hc, div_mul_cancel₀ _ hqq.ne']
  let v := t + c • q
  let w := t + (-c) • q
  have hpair (a b : ℝ) :
      g.inner x (t + a • q) (t + b • q) = g.inner x t t + a * (b * g.inner x q q) := by
    simp only [addL, addR, smulL, smulR, g.inner_symm hx q t, htq, mul_zero, zero_add,
      add_zero] <;> ring
  have hv : g.IsNull x v := by
    change g.inner x v v = 0
    rw [hpair, hcq, add_neg_cancel]
  have hw : g.IsNull x w := by
    change g.inner x w w = 0
    rw [hpair]
    simp only [neg_mul, mul_neg, neg_neg, hcq, add_neg_cancel]
  have hvw : g.inner x v w ≠ 0 := by
    rw [hpair, neg_mul, mul_neg, hcq]
    linarith
  have hvE (i : Fin 2) : g.inner x v (E i) = 0 := by
    simp [v, addL, smulL, htE, hqE]
  have hwE (i : Fin 2) : g.inner x w (E i) = 0 := by
    change g.inner x (t + (-c) • q) (E i) = 0
    rw [addL, smulL, htE, hqE, mul_zero, add_zero]
  have hv0 : v ≠ 0 := fun h => hvw (by simp [h, MetricField.inner])
  have hw0 : w ≠ 0 := fun h => hvw (by simp [h, MetricField.inner])
  have orient (z : V) (hz : g.IsNull x z) (hz0 : z ≠ 0)
      (hzE : ∀ i, g.inner x z (E i) = 0) :
      ∃ a : NormalizedNull g x e E T, ∃ r : ℝ, r ≠ 0 ∧ a.val = r • z := by
    rcases (SplitAtlas.null_time_ne_zero e hx hz hz0).lt_or_gt with hn | hp
    · have hn' : g.IsNull x ((-1 : ℝ) • z) := by
        simp only [MetricField.IsNull, smulL, smulR, mul_zero,
          show g.inner x z z = 0 from hz]
      have hf' : e.IsFutureDirected x ((-1 : ℝ) • z) := by
        unfold OrthonormalCoframe.IsFutureDirected
        simpa [Pi.smul_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib] using neg_pos.mpr hn
      have hE' (i : Fin 2) : g.inner x ((-1 : ℝ) • z) (E i) = 0 := by
        rw [smulL, hzE i, mul_zero]
      have hneg := (SplitAtlas.null_future_iff_inner_neg e hx hn' hf'.ne_zero ht htf).mp hf'
      refine ⟨ofVector hx ht htf hn' hf' hE', (-g.inner x ((-1 : ℝ) • z) T)⁻¹ * (-1),
        mul_ne_zero (inv_ne_zero (neg_ne_zero.mpr hneg.ne)) (by norm_num), ?_⟩
      exact smul_smul _ _ _
    · have hneg := (SplitAtlas.null_future_iff_inner_neg e hx hz hz0 ht htf).mp hp
      exact ⟨ofVector hx ht htf hz hp hzE, _, inv_ne_zero (neg_ne_zero.mpr hneg.ne), rfl⟩
  obtain ⟨a, r, hr, ha⟩ := orient v hv hv0 hvE
  obtain ⟨b, s, hs, hb⟩ := orient w hw hw0 hwE
  have hab : g.inner x a.val b.val ≠ 0 := by
    rw [ha, hb, smulL, smulR]
    exact mul_ne_zero hr (mul_ne_zero hs hvw)
  refine ⟨a, b, ?_, eq_or_eq hx hE a b hab⟩
  intro h
  exact hab (by rw [h]; exact b.property.1)

/-- Reversing the order of the two representatives retains their exhaustiveness. -/
theorem swap_pair {a b : NormalizedNull g x e E T}
    (hab : a ≠ b ∧ ∀ z, z = a ∨ z = b) :
    b ≠ a ∧ ∀ z, z = b ∨ z = a :=
  ⟨Ne.symm hab.1, fun z => (hab.2 z).symm⟩

/-- Two local enumerations agree in order or agree after transposition. -/
theorem compare_pairs {a b c d : NormalizedNull g x e E T}
    (hab : ∀ z, z = a ∨ z = b) (hcd : c ≠ d) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  rcases hab c with hc | hc <;> rcases hab d with hd | hd
  · exact False.elim (hcd (hc.trans hd.symm))
  · exact Or.inl ⟨hc, hd⟩
  · exact Or.inr ⟨hc, hd⟩
  · exact False.elim (hcd (hc.trans hd.symm))

/-- The Jacobian carries normalized normals to normalized normals.
The transformed observer fixes orientation in the target chart. -/
noncomputable def changeChart {g' : MetricField 4} (φ : ChartTransition g g')
    (h : x ∈ φ.overlap) (e' : OrthonormalCoframe 3 g' (-1))
    (ht : g.IsTimelike x T) (hf : e.IsFutureDirected x T)
    (hf' : e'.IsFutureDirected (φ.toFun x) (jacobian φ.toFun x *ᵥ T)) :
    NormalizedNull g x e E T ≃
      NormalizedNull g' (φ.toFun x) e' (fun i => jacobian φ.toFun x *ᵥ E i)
        (jacobian φ.toFun x *ᵥ T) := by
  let J := jacobian φ.toFun x
  letI : Invertible J := J.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr (φ.det_ne_zero x h))
  let M := J.toLinearEquiv' inferInstance
  have metric (v w : V) : g'.inner (φ.toFun x) (M v) (M w) = g.inner x v w :=
    SplitAtlas.inner_mulVec_transition φ h v w
  have ht' : g'.IsTimelike (φ.toFun x) (M T) := by
    change g'.inner (φ.toFun x) (M T) (M T) < 0
    rwa [metric]
  have pred (v : V) :
      (g.IsNull x v ∧ e.IsFutureDirected x v ∧
        (∀ i, g.inner x v (E i) = 0) ∧ g.inner x v T = -1) ↔
      (g'.IsNull (φ.toFun x) (M v) ∧ e'.IsFutureDirected (φ.toFun x) (M v) ∧
        (∀ i, g'.inner (φ.toFun x) (M v) (M (E i)) = 0) ∧
        g'.inner (φ.toFun x) (M v) (M T) = -1) := by
    constructor
    · rintro ⟨hn, hv, ho, hnorm⟩
      have hn' : g'.IsNull (φ.toFun x) (M v) := by
        change g'.inner (φ.toFun x) (M v) (M v) = 0
        rwa [metric]
      have hv0 : M v ≠ 0 := fun hz => hv.ne_zero (M.injective (hz.trans M.map_zero.symm))
      refine ⟨hn', (SplitAtlas.null_future_iff_inner_neg e' (φ.mapsTo h)
        hn' hv0 ht' hf').mpr ?_, fun i => (metric _ _).trans (ho i), (metric _ _).trans hnorm⟩
      rw [metric, hnorm]
      norm_num
    · rintro ⟨hn, hv, ho, hnorm⟩
      have hn' : g.IsNull x v := (metric v v).symm.trans hn
      have hv0 : v ≠ 0 := fun hz => hv.ne_zero (by rw [hz, M.map_zero])
      have hnorm' := (metric v T).symm.trans hnorm
      refine ⟨hn', (SplitAtlas.null_future_iff_inner_neg e (φ.subset_domain h)
        hn' hv0 ht hf).mpr ?_, fun i => (metric _ _).symm.trans (ho i), hnorm'⟩
      rw [hnorm']
      norm_num
  exact M.toEquiv.subtypeEquiv pred

end NormalizedNull

namespace Surface

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
    {S : Type*} [TopologicalSpace S] (L : Surface A S)

/-- The fibre at a point of the surface in its selected ambient chart. -/
abbrev NormalFibre (s : S) (T : V) :=
  NormalizedNull (A.atlas.chart (L.index s)) (L.point s)
    (A.coframe (L.index s)) (L.tangent s s) T

theorem normalFibre_exists_pair (s : S) (T : V)
    (ht : (A.atlas.chart (L.index s)).IsTimelike (L.point s) T)
    (htf : (A.coframe (L.index s)).IsFutureDirected (L.point s) T) :
    ∃ a b : L.NormalFibre s T, a ≠ b ∧ ∀ z, z = a ∨ z = b :=
  NormalizedNull.exists_pair (L.point_mem s) (L.orthonormal s) ht htf

end Surface

end PseudoRiemannian.Penrose
