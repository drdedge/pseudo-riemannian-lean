import PseudoRiemannian.Matter.EnergyConditions.PenroseScreenBoundary
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextBundle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Local normal frames along a parametrized screen -/

namespace PseudoRiemannian.Penrose.NormalizedNull

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {g : MetricField 4} {p : B → V} {u : B}
variable {n : WithTop ℕ∞}

private theorem inner_contDiffAt (hg : g.IsSmooth n) (hp : ContDiffAt ℝ n p u)
    (hx : p u ∈ g.domain) {a b : B → V} (ha : ContDiffAt ℝ n a u)
    (hb : ContDiffAt ℝ n b u) :
    ContDiffAt ℝ n (fun y => g.inner (p y) (a y) (b y)) u := by
  unfold MetricField.inner
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((((hg i j).contDiffAt (g.isOpen_domain.mem_nhds hx)).comp u hp).mul
      (contDiffAt_pi.mp ha i)).mul (contDiffAt_pi.mp hb j)

private theorem inner_add_left {x : V} (a b c : V) :
    g.inner x (a + b) c = g.inner x a c + g.inner x b c :=
  g.inner_add_left x a b c

private theorem inner_add_right {x : V} (a b c : V) :
    g.inner x a (b + c) = g.inner x a b + g.inner x a c :=
  g.inner_add_right x a b c

private theorem inner_smul_left {x : V} (r : ℝ) (a b : V) :
    g.inner x (r • a) b = r * g.inner x a b :=
  g.inner_smul_left x r a b

private theorem inner_smul_right {x : V} (r : ℝ) (a b : V) :
    g.inner x a (r • b) = r * g.inner x a b :=
  g.inner_smul_right x r a b

private theorem inner_sub_left {x : V} (a b c : V) :
    g.inner x (a - b) c = g.inner x a c - g.inner x b c := by
  rw [sub_eq_add_neg a b, inner_add_left, ← neg_one_smul ℝ b, inner_smul_left]
  ring

/-- Gram–Schmidt extends an orthonormal tangent pair at a patch centre.
The orthogonality condition against the two fields is unchanged. -/
theorem locally_orthonormal_screen {D : Fin 2 → B → V} (hg : g.IsSmooth n)
    (hp : ContDiffAt ℝ n p u) (hx : p u ∈ g.domain)
    (hD : ∀ i, ContDiffAt ℝ n (D i) u)
    (h0 : ∀ i j, g.inner (p u) (D i u) (D j u) = if i = j then 1 else 0) :
    ∃ E : Fin 2 → B → V, (∀ i, ContDiffAt ℝ n (E i) u) ∧
      (∀ᶠ y in 𝓝 u, (∀ i j, g.inner (p y) (E i y) (E j y) =
          if i = j then 1 else 0) ∧
        ∀ v, (∀ i, g.inner (p y) v (D i y) = 0) ↔ ∀ i, g.inner (p y) v (E i y) = 0) := by
  let aa (y : B) := g.inner (p y) (D 0 y) (D 0 y)
  let ab (y : B) := g.inner (p y) (D 1 y) (D 0 y)
  let d (y : B) := D 1 y - (ab y / aa y) • D 0 y
  let dd (y : B) := g.inner (p y) (d y) (d y)
  let E : Fin 2 → B → V := Fin.cases (fun y => (Real.sqrt (aa y))⁻¹ • D 0 y)
    (fun _ y => (Real.sqrt (dd y))⁻¹ • d y)
  have haa : aa u = 1 := by simpa [aa] using h0 0 0
  have hab : ab u = 0 := by simpa [ab] using h0 1 0
  have hdu : d u = D 1 u := by simp [d, hab]
  have hdd : dd u = 1 := by simpa [dd, hdu] using h0 1 1
  have haa' := inner_contDiffAt hg hp hx (hD 0) (hD 0)
  have hab' := inner_contDiffAt hg hp hx (hD 1) (hD 0)
  have hd' : ContDiffAt ℝ n d u :=
    (hD 1).sub ((hab'.div haa' (show aa u ≠ 0 by simp [haa])).smul (hD 0))
  have hdd' := inner_contDiffAt hg hp hx hd' hd'
  refine ⟨E, ?_, ?_⟩
  · intro i
    have haapos : 0 < aa u := by simp [haa]
    have hddpos : 0 < dd u := by simp [hdd]
    have ha : ContDiffAt ℝ n (fun y => Real.sqrt (aa y)) u :=
      (Real.contDiffAt_sqrt haapos.ne').comp u haa'
    have hb : ContDiffAt ℝ n (fun y => Real.sqrt (dd y)) u :=
      (Real.contDiffAt_sqrt hddpos.ne').comp u hdd'
    fin_cases i
    · exact (ha.inv (Real.sqrt_pos.2 haapos).ne').smul (hD 0)
    · exact (hb.inv (Real.sqrt_pos.2 hddpos).ne').smul hd'
  filter_upwards [hp.continuousAt (g.isOpen_domain.mem_nhds hx),
    continuousAt_const.eventually_lt haa'.continuousAt (show 0 < aa u by simp [haa]),
    continuousAt_const.eventually_lt hdd'.continuousAt (show 0 < dd u by simp [hdd])] with y hy ha hb
  have ha0 := (Real.sqrt_pos.2 ha).ne'
  have hb0 := (Real.sqrt_pos.2 hb).ne'
  have hda : g.inner (p y) (d y) (D 0 y) = 0 := by
    change g.inner (p y) (D 1 y - (ab y / aa y) • D 0 y) (D 0 y) = 0
    rw [inner_sub_left, inner_smul_left]
    change ab y - ab y / aa y * aa y = 0
    rw [div_mul_cancel₀ _ ha.ne', sub_self]
  have unit (z : V) (hz : 0 < g.inner (p y) z z) :
      g.inner (p y) ((Real.sqrt (g.inner (p y) z z))⁻¹ • z)
        ((Real.sqrt (g.inner (p y) z z))⁻¹ • z) = 1 := by
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, ← sq, inv_pow,
      Real.sq_sqrt hz.le, inv_mul_cancel₀ hz.ne']
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact unit (D 0 y) ha
    · change g.inner (p y) ((Real.sqrt (aa y))⁻¹ • D 0 y)
        ((Real.sqrt (dd y))⁻¹ • d y) = 0
      rw [g.inner_symm hy, inner_smul_left, inner_smul_right, hda, mul_zero, mul_zero]
    · change g.inner (p y) ((Real.sqrt (dd y))⁻¹ • d y)
        ((Real.sqrt (aa y))⁻¹ • D 0 y) = 0
      rw [inner_smul_left, inner_smul_right, hda, mul_zero, mul_zero]
    · exact unit (d y) hb
  · intro v
    have eq0 : g.inner (p y) v (E 0 y) = (Real.sqrt (aa y))⁻¹ * g.inner (p y) v (D 0 y) :=
      inner_smul_right _ _ _
    have eq1 : g.inner (p y) v (E 1 y) = (Real.sqrt (dd y))⁻¹ *
        (g.inner (p y) v (D 1 y) - (ab y / aa y) * g.inner (p y) v (D 0 y)) := by
      change g.inner (p y) v ((Real.sqrt (dd y))⁻¹ • d y) = _
      rw [inner_smul_right, g.inner_symm hy v (d y)]
      simp only [d, inner_sub_left, inner_smul_left,
        g.inner_symm hy (D 0 y) v, g.inner_symm hy (D 1 y) v]
    constructor
    · intro h i
      fin_cases i
      · change g.inner (p y) v (E 0 y) = 0
        rw [eq0, h 0, mul_zero]
      · change g.inner (p y) v (E 1 y) = 0
        rw [eq1, h 0, h 1, mul_zero, sub_zero, mul_zero]
    · intro h
      have e0 := (mul_eq_zero.mp (eq0.symm.trans (h 0))).resolve_left (inv_ne_zero ha0)
      have e1 := (mul_eq_zero.mp (eq1.symm.trans (h 1))).resolve_left (inv_ne_zero hb0)
      rw [e0, mul_zero, sub_zero] at e1
      intro i
      fin_cases i
      · exact e0
      · exact e1

private theorem normalized (e : OrthonormalCoframe 3 g (-1)) {x T : V}
    {E : Fin 2 → V} (hy : x ∈ g.domain) (ht : g.IsTimelike x T)
    (htf : e.IsFutureDirected x T) {z : V} (hz : g.IsNull x z)
    (hz0 : z ≠ 0) (hzE : ∀ i, g.inner x z (E i) = 0) :
    g.inner x z T ≠ 0 ∧ ∃ k : NormalizedNull g x e E T,
      k.val = (-g.inner x z T)⁻¹ • z := by
  let m := g.inner x z T
  have hm : m ≠ 0 := by
    intro he
    have hf' := SplitAtlas.null_future_iff_inner_neg e hy hz hz0 ht htf
    obtain hn | hp := (SplitAtlas.null_time_ne_zero e hy hz hz0).lt_or_gt
    · have hzn : g.IsNull x ((-1 : ℝ) • z) := by
        simp only [MetricField.IsNull, inner_smul_left, inner_smul_right, mul_zero,
          show g.inner x z z = 0 from hz]
      have hzf : e.IsFutureDirected x ((-1 : ℝ) • z) := by
        unfold OrthonormalCoframe.IsFutureDirected
        simpa [Pi.smul_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib] using neg_pos.mpr hn
      have hlt := (SplitAtlas.null_future_iff_inner_neg e hy hzn hzf.ne_zero ht htf).mp hzf
      rw [inner_smul_left, show g.inner x z T = 0 from he, mul_zero] at hlt
      exact (lt_irrefl _) hlt
    · exact (hf'.mp hp).ne he
  let k := (-m)⁻¹ • z
  have hk : g.IsNull x k := by
    simp only [k, MetricField.IsNull, inner_smul_left, inner_smul_right, mul_zero,
      show g.inner x z z = 0 from hz]
  have hk0 : k ≠ 0 := smul_ne_zero (inv_ne_zero (neg_ne_zero.mpr hm)) hz0
  have hnorm : g.inner x k T = -1 := by
    rw [inner_smul_left]
    change (-m)⁻¹ * m = -1
    field_simp [hm]
  have hkf := (SplitAtlas.null_future_iff_inner_neg e hy hk hk0 ht htf).mpr
    (by rw [hnorm]; norm_num)
  refine ⟨hm, ⟨k, hk, hkf, ?_, hnorm⟩, rfl⟩
  intro i
  change g.inner x ((-m)⁻¹ • z) (E i) = 0
  rw [inner_smul_left, hzE, mul_zero]

private def IsTransverseNullPair (p : B → V) (E : Fin 2 → B → V) (v w : B → V) (y : B) : Prop :=
  g.IsNull (p y) (v y) ∧ g.IsNull (p y) (w y) ∧ g.inner (p y) (v y) (w y) ≠ 0 ∧
    (∀ i, g.inner (p y) (v y) (E i y) = 0) ∧ (∀ i, g.inner (p y) (w y) (E i y) = 0)

private def IsNormalBasis (p : B → V) (E : Fin 2 → B → V) (t q : B → V) (y : B) : Prop :=
  g.inner (p y) (t y) (t y) < 0 ∧ 0 < g.inner (p y) (q y) (q y) ∧
    g.inner (p y) (q y) (t y) = 0 ∧
    (∀ i, g.inner (p y) (t y) (E i y) = 0) ∧ (∀ i, g.inner (p y) (q y) (E i y) = 0)

private theorem project_seed {E : Fin 2 → B → V} (hg : g.IsSmooth n)
    (hp : ContDiffAt ℝ n p u) (hx : p u ∈ g.domain)
    (hE : ∀ i, ContDiffAt ℝ n (E i) u)
    (hOrtho : ∀ᶠ y in 𝓝 u, ∀ i j,
      g.inner (p y) (E i y) (E j y) = if i = j then 1 else 0)
    (z : V) (hz : ∀ i, g.inner (p u) z (E i u) = 0) :
    ∃ t : B → V, t u = z ∧ ContDiffAt ℝ n t u ∧
      ∀ᶠ y in 𝓝 u, ∀ i, g.inner (p y) (t y) (E i y) = 0 := by
  let t (y : B) := z -
    (g.inner (p y) z (E 0 y) • E 0 y + g.inner (p y) z (E 1 y) • E 1 y)
  have hd : ContDiffAt ℝ n t u :=
    contDiffAt_const.sub (((inner_contDiffAt hg hp hx contDiffAt_const (hE 0)).smul
      (hE 0)).add ((inner_contDiffAt hg hp hx contDiffAt_const (hE 1)).smul (hE 1)))
  refine ⟨t, by simp [t, hz], hd, ?_⟩
  filter_upwards [hOrtho] with y ho
  intro i
  simp only [t, inner_sub_left, inner_add_left, inner_smul_left, ho]
  fin_cases i <;> simp

private theorem orthogonalize_local {E : Fin 2 → B → V} {t r : B → V}
    (hg : g.IsSmooth n) (hp : ContDiffAt ℝ n p u) (hx : p u ∈ g.domain)
    (ht' : ContDiffAt ℝ n t u) (hr' : ContDiffAt ℝ n r u)
    (htneg : g.inner (p u) (t u) (t u) < 0) (hrpos : 0 < g.inner (p u) (r u) (r u))
    (hrt : g.inner (p u) (r u) (t u) = 0)
    (htE : ∀ᶠ y in 𝓝 u, ∀ i, g.inner (p y) (t y) (E i y) = 0)
    (hrE : ∀ᶠ y in 𝓝 u, ∀ i, g.inner (p y) (r y) (E i y) = 0) :
    ∃ q : B → V, ContDiffAt ℝ n q u ∧
      ∀ᶠ y in 𝓝 u, IsNormalBasis (g := g) p E t q y := by
  let q (y : B) := r y - (g.inner (p y) (r y) (t y) / g.inner (p y) (t y) (t y)) • t y
  have hq_u : q u = r u := by simp [q, hrt]
  have hqpos : 0 < g.inner (p u) (q u) (q u) := by simpa [hq_u] using hrpos
  have htt := inner_contDiffAt hg hp hx ht' ht'
  have hq' : ContDiffAt ℝ n q u :=
    hr'.sub (((inner_contDiffAt hg hp hx hr' ht').div htt htneg.ne).smul ht')
  have hqq := inner_contDiffAt hg hp hx hq' hq'
  refine ⟨q, hq', ?_⟩
  filter_upwards [htE, hrE, htt.continuousAt.eventually_lt continuousAt_const htneg,
    continuousAt_const.eventually_lt hqq.continuousAt hqpos] with y htEy hrEy ht hq
  have hqt : g.inner (p y) (q y) (t y) = 0 := by
    simp only [q, inner_sub_left, inner_smul_left, div_mul_cancel₀ _ ht.ne, sub_self]
  refine ⟨ht, hq, hqt, htEy, ?_⟩
  intro i
  simp [q, inner_sub_left, inner_smul_left, htEy, hrEy]

private theorem exists_local_basis (e : OrthonormalCoframe 3 g (-1))
    {E : Fin 2 → B → V} (hg : g.IsSmooth n)
    (hp : ContDiffAt ℝ n p u) (hx : p u ∈ g.domain)
    (hE : ∀ i, ContDiffAt ℝ n (E i) u)
    (hOrtho : ∀ᶠ y in 𝓝 u, ∀ i j,
      g.inner (p y) (E i y) (E j y) = if i = j then 1 else 0) :
    ∃ t q : B → V, ContDiffAt ℝ n t u ∧ ContDiffAt ℝ n q u ∧
      ∀ᶠ y in 𝓝 u, IsNormalBasis (g := g) p E t q y := by
  obtain ⟨t₀, q₀, ht₀, hq₀, htq₀, htE, hqE⟩ := exists_normal_basis e hx hOrtho.self_of_nhds
  obtain ⟨t, ht_u, ht, htE'⟩ := project_seed hg hp hx hE hOrtho t₀ htE
  obtain ⟨r, hr_u, hr, hrE'⟩ := project_seed hg hp hx hE hOrtho q₀ hqE
  have htneg : g.inner (p u) (t u) (t u) < 0 := by rwa [ht_u]
  have hrpos : 0 < g.inner (p u) (r u) (r u) := by rwa [hr_u]
  have hrt : g.inner (p u) (r u) (t u) = 0 := by
    rw [hr_u, ht_u, g.inner_symm hx q₀ t₀, htq₀]
  obtain ⟨q, hq, hBasis⟩ := orthogonalize_local hg hp hx ht hr htneg hrpos hrt htE' hrE'
  exact ⟨t, q, ht, hq, hBasis⟩

private theorem pointwise_null_pair {x t q : V} {E : Fin 2 → V} (hx : x ∈ g.domain)
    (ht : g.inner x t t < 0) (hqt : g.inner x q t = 0)
    (htE : ∀ i, g.inner x t (E i) = 0) (hqE : ∀ i, g.inner x q (E i) = 0)
    (c : ℝ) (hcq : c * (c * g.inner x q q) = -g.inner x t t) :
    let v := t + c • q
    let w := t + (-c) • q
    g.IsNull x v ∧ g.IsNull x w ∧ g.inner x v w ≠ 0 ∧
      (∀ i, g.inner x v (E i) = 0) ∧ (∀ i, g.inner x w (E i) = 0) := by
  have hpair (a b : ℝ) :
      g.inner x (t + a • q) (t + b • q) = g.inner x t t + a * (b * g.inner x q q) := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      g.inner_symm hx t q, hqt, mul_zero, add_zero, zero_add] <;> ring
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold MetricField.IsNull
    rw [hpair, hcq, add_neg_cancel]
  · unfold MetricField.IsNull
    rw [hpair]
    simp only [neg_mul, mul_neg, neg_neg, hcq, add_neg_cancel]
  · rw [hpair, neg_mul, mul_neg, hcq, neg_neg]
    exact ne_of_lt (by simpa only [add_zero] using add_lt_add ht ht)
  · intro i
    rw [inner_add_left, inner_smul_left, htE i, hqE i, mul_zero, add_zero]
  · intro i
    rw [inner_add_left, inner_smul_left, htE i, hqE i, mul_zero, add_zero]

private theorem local_null_scale {a b : B → ℝ}
    (ha : ContDiffAt ℝ n a u) (hb : ContDiffAt ℝ n b u)
    (h : ∀ᶠ y in 𝓝 u, a y < 0 ∧ 0 < b y) :
    ∃ c : B → ℝ, ContDiffAt ℝ n c u ∧ ∀ᶠ y in 𝓝 u, c y * (c y * b y) = -a y := by
  let c (y : B) := Real.sqrt (-a y / b y)
  obtain ⟨hau, hbu⟩ := h.self_of_nhds
  have hc : ContDiffAt ℝ n c u :=
    (Real.contDiffAt_sqrt (div_pos (neg_pos.mpr hau) hbu).ne').comp u
      (ha.neg.div hb hbu.ne')
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with y hy
  rw [← mul_assoc, ← sq]
  change Real.sqrt (-a y / b y) ^ 2 * b y = _
  rw [Real.sq_sqrt (div_pos (neg_pos.mpr hy.1) hy.2).le, div_mul_cancel₀ _ hy.2.ne']

private theorem combine_local_null_pair {E : Fin 2 → B → V} {t q : B → V} {c : B → ℝ}
    (hp : ContinuousAt p u) (hx : p u ∈ g.domain)
    (ht' : ContDiffAt ℝ n t u) (hq' : ContDiffAt ℝ n q u) (hc' : ContDiffAt ℝ n c u)
    (hBasis : ∀ᶠ y in 𝓝 u, IsNormalBasis (g := g) p E t q y)
    (hcq : ∀ᶠ y in 𝓝 u, c y * (c y * g.inner (p y) (q y) (q y)) = -g.inner (p y) (t y) (t y)) :
    ∃ v w : B → V, ContDiffAt ℝ n v u ∧ ContDiffAt ℝ n w u ∧
      ∀ᶠ y in 𝓝 u, IsTransverseNullPair (g := g) p E v w y := by
  let v (y : B) := t y + c y • q y
  let w (y : B) := t y + (-c y) • q y
  have hv' : ContDiffAt ℝ n v u := ht'.add (hc'.smul hq')
  have hw' : ContDiffAt ℝ n w u := ht'.add (hc'.neg.smul hq')
  refine ⟨v, w, hv', hw', ?_⟩
  filter_upwards [hp (g.isOpen_domain.mem_nhds hx), hBasis, hcq] with y hy hB hc
  exact pointwise_null_pair hy hB.1 hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2 (c y) hc

private theorem local_raw_pair_of_basis {E : Fin 2 → B → V} {t q : B → V}
    (hg : g.IsSmooth n) (hp : ContDiffAt ℝ n p u) (hx : p u ∈ g.domain)
    (ht' : ContDiffAt ℝ n t u) (hq' : ContDiffAt ℝ n q u)
    (hBasis : ∀ᶠ y in 𝓝 u, IsNormalBasis (g := g) p E t q y) :
    ∃ v w : B → V, ContDiffAt ℝ n v u ∧ ContDiffAt ℝ n w u ∧
      ∀ᶠ y in 𝓝 u, IsTransverseNullPair (g := g) p E v w y := by
  have htt := inner_contDiffAt hg hp hx ht' ht'
  have hqq := inner_contDiffAt hg hp hx hq' hq'
  obtain ⟨c, hc', hcq⟩ := local_null_scale htt hqq
    (hBasis.mono fun y hy => ⟨hy.1, hy.2.1⟩)
  exact combine_local_null_pair hp.continuousAt hx ht' hq' hc' hBasis hcq

private theorem normalize_local_pair (e : OrthonormalCoframe 3 g (-1))
    {E : Fin 2 → B → V} {T v w : B → V} (hg : g.IsSmooth n)
    (hp : ContDiffAt ℝ n p u) (hx : p u ∈ g.domain)
    (hOrtho : ∀ᶠ y in 𝓝 u, ∀ i j,
      g.inner (p y) (E i y) (E j y) = if i = j then 1 else 0)
    (hT : ContDiffAt ℝ n T u)
    (hObs : ∀ᶠ y in 𝓝 u, g.IsTimelike (p y) (T y) ∧ e.IsFutureDirected (p y) (T y))
    (hv' : ContDiffAt ℝ n v u) (hw' : ContDiffAt ℝ n w u)
    (hVW : ∀ᶠ y in 𝓝 u, IsTransverseNullPair (g := g) p E v w y) :
    ∃ a b : B → V, ContDiffAt ℝ n a u ∧ ContDiffAt ℝ n b u ∧
      ∀ᶠ y in 𝓝 u, ∃ v w : NormalizedNull g (p y) e (fun i => E i y) (T y),
        v.val = a y ∧ w.val = b y ∧ v ≠ w ∧ ∀ z, z = v ∨ z = w := by
  let a (y : B) := (-g.inner (p y) (v y) (T y))⁻¹ • v y
  let b (y : B) := (-g.inner (p y) (w y) (T y))⁻¹ • w y
  have nz {y : B} (h : g.inner (p y) (v y) (w y) ≠ 0) :
      v y ≠ 0 ∧ w y ≠ 0 :=
    ⟨fun hv => h (by simp [hv, MetricField.inner]), fun hw => h (by simp [hw, MetricField.inner])⟩
  obtain ⟨hv, hw, hvw, hvE, hwE⟩ := hVW.self_of_nhds
  have ht'u := hObs.self_of_nhds
  have hmu := (normalized e hx ht'u.1 ht'u.2 hv (nz hvw).1 hvE).1
  have hnu := (normalized e hx ht'u.1 ht'u.2 hw (nz hvw).2 hwE).1
  refine ⟨a, b, ?_, ?_, ?_⟩
  · exact (((inner_contDiffAt hg hp hx hv' hT).neg.inv (neg_ne_zero.mpr hmu)).smul hv')
  · exact (((inner_contDiffAt hg hp hx hw' hT).neg.inv (neg_ne_zero.mpr hnu)).smul hw')
  filter_upwards [hp.continuousAt (g.isOpen_domain.mem_nhds hx), hOrtho, hObs, hVW] with y hy ho ht hvw
  obtain ⟨hv, hw, hvw, hvE, hwE⟩ := hvw
  obtain ⟨hm, vN, ha⟩ := normalized e hy ht.1 ht.2 hv (nz hvw).1 hvE
  obtain ⟨hn, wN, hb⟩ := normalized e hy ht.1 ht.2 hw (nz hvw).2 hwE
  have hAB : g.inner (p y) vN.val wN.val ≠ 0 := by
    rw [ha, hb, inner_smul_left, inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (neg_ne_zero.mpr hm))
      (mul_ne_zero (inv_ne_zero (neg_ne_zero.mpr hn)) hvw)
  refine ⟨vN, wN, ha, hb, ?_, eq_or_eq hy ho vN wN hAB⟩
  intro he
  exact hAB (by rw [he]; exact wN.property.1)

/-- The two normalized normal fields extend with the regularity of an
orthonormal screen frame and the observer. Each field is defined on the
coordinate parameter space and has the stated properties near the centre. -/
theorem locally_normalized_pair (e : OrthonormalCoframe 3 g (-1))
    {E : Fin 2 → B → V} {T : B → V} (hg : g.IsSmooth n)
    (hp : ContDiffAt ℝ n p u) (hx : p u ∈ g.domain)
    (hE : ∀ i, ContDiffAt ℝ n (E i) u)
    (hOrtho : ∀ᶠ y in 𝓝 u, ∀ i j,
      g.inner (p y) (E i y) (E j y) = if i = j then 1 else 0)
    (hT : ContDiffAt ℝ n T u)
    (hObs : ∀ᶠ y in 𝓝 u, g.IsTimelike (p y) (T y) ∧ e.IsFutureDirected (p y) (T y)) :
    ∃ a b : B → V, ContDiffAt ℝ n a u ∧ ContDiffAt ℝ n b u ∧
      ∀ᶠ y in 𝓝 u, ∃ v w : NormalizedNull g (p y) e (fun i => E i y) (T y),
        v.val = a y ∧ w.val = b y ∧ v ≠ w ∧ ∀ z, z = v ∨ z = w := by
  obtain ⟨t, q, ht, hq, hBasis⟩ := exists_local_basis e hg hp hx hE hOrtho
  obtain ⟨v, w, hv, hw, hVW⟩ := local_raw_pair_of_basis hg hp hx ht hq hBasis
  exact normalize_local_pair e hg hp hx hOrtho hT hObs hv hw hVW

end PseudoRiemannian.Penrose.NormalizedNull


namespace PseudoRiemannian.Penrose.Surface

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] (L : Surface A S)

/-- On the coordinate patch the normalized directions have two local
C¹ representatives. The displayed orthogonality equivalence identifies the
orthonormalized basis with the actual parametrized tangent pair. -/
theorem patch_normal_fields (s : S) (T : B → V)
    (hg : (A.atlas.chart (L.index s)).IsSmooth 1)
    (hT : ContDiffAt ℝ 1 T (L.patch s s))
    (hObs : ∀ᶠ y in 𝓝 (L.patch s s),
      (A.atlas.chart (L.index s)).IsTimelike ((L.parametrization s).point y) (T y) ∧
      (A.coframe (L.index s)).IsFutureDirected ((L.parametrization s).point y) (T y)) :
    ∃ E : Fin 2 → B → V, ∃ a b : B → V,
      ContDiffAt ℝ 1 a (L.patch s s) ∧ ContDiffAt ℝ 1 b (L.patch s s) ∧
      ∀ᶠ y in 𝓝 (L.patch s s),
        let g := A.atlas.chart (L.index s)
        let p := (L.parametrization s).point
        (∀ z, (∀ i : Fin 2, g.inner (p y) z (fderiv ℝ p y (Pi.single i 1)) = 0) ↔
          ∀ i, g.inner (p y) z (E i y) = 0) ∧
        ∃ v w : NormalizedNull g (p y) (A.coframe (L.index s)) (fun i => E i y) (T y),
          v.val = a y ∧ w.val = b y ∧ v ≠ w ∧ ∀ z, z = v ∨ z = w := by
  let p := (L.parametrization s).point
  let u := L.patch s s
  let D (i : Fin 2) (y : B) := fderiv ℝ p y (Pi.single i 1)
  have he : p u = L.point s := by
    simp [p, u, parametrization, point, (L.patch s).left_inv (L.centre s)]
  have hp : ContDiffAt ℝ 2 p u := (L.regular s).contDiffAt
    ((L.patch s).open_target.mem_nhds ((L.patch s).map_source (L.centre s)))
  have hp' := hp.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hx : p u ∈ (A.atlas.chart (L.index s)).domain := he ▸ L.point_mem s
  have hD (i : Fin 2) : ContDiffAt ℝ 1 (D i) u :=
    (hp.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
  have h₀ : ∀ i j, (A.atlas.chart (L.index s)).inner (p u) (D i u) (D j u) =
      if i = j then 1 else 0 := by
    intro i j
    rw [he]
    exact L.orthonormal s i j
  obtain ⟨E, hE, hold⟩ := NormalizedNull.locally_orthonormal_screen hg hp' hx hD h₀
  obtain ⟨a, b, ha, hb, hpair⟩ := NormalizedNull.locally_normalized_pair
    (A.coframe (L.index s)) hg hp' hx hE (hold.mono fun _ hz => hz.1) hT hObs
  refine ⟨E, a, b, ha, hb, ?_⟩
  filter_upwards [hold, hpair] with y hy h
  exact ⟨hy.2, h⟩

end PseudoRiemannian.Penrose.Surface
