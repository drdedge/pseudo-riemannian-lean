import PseudoRiemannian.Matter.EnergyConditions.PenroseNextTransport

/-! Chart subdivisions of compact arcs and local parallel frames. -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped Matrix ContDiff

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

local notation "V" => (Fin 4 → ℝ)

/-- A uniform subdivision of any compact continuous arc can be placed
in atlas charts, one chart per closed subinterval. -/
theorem exists_chart_subdivision {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Icc a b, ContinuousAt γ t) :
    ∃ (N : ℕ) (t : ℕ → ℝ), 0 < N ∧ Monotone t ∧ t 0 = a ∧ t N = b ∧
      ∀ k < N, ∃ i, MapsTo γ (Icc (t k) (t (k + 1))) (A.coord i).source := by
  let U (i : ι) := interior (γ ⁻¹' (A.coord i).source)
  have hcover : Icc a b ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨i, hi⟩ := A.cover (γ x)
    exact mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr
      (hγ x hx ((A.coord i).open_source.mem_nhds hi))⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun _ => isOpen_interior) hcover
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hN' : 0 < (N : ℝ) := (div_nonneg (sub_nonneg.mpr hab) hδ.le).trans_lt hN
  have hstep : (b - a) / (N : ℝ) < δ := by
    apply (div_lt_iff₀ hN').mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp hN
  let t (k : ℕ) := a + (k : ℝ) * ((b - a) / N)
  have hmono : Monotone t := by
    intro k l hkl
    have hkl' : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
    exact add_le_add_right (mul_le_mul_of_nonneg_right hkl'
      (div_nonneg (sub_nonneg.mpr hab) hN'.le)) a
  have hzero : t 0 = a := by simp [t]
  have hend : t N = b := by
    dsimp [t]
    rw [mul_comm (N : ℝ), div_mul_cancel₀ _ hN'.ne']
    ring
  refine ⟨N, t, by exact_mod_cast hN', hmono, hzero, hend, ?_⟩
  intro k hk
  have htk : t k ∈ Icc a b := ⟨hzero ▸ hmono (Nat.zero_le k), hend ▸ hmono hk.le⟩
  obtain ⟨i, hi⟩ := hball (t k) htk
  refine ⟨i, fun x hx => show x ∈ γ ⁻¹' (A.coord i).source from interior_subset (hi ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
  have hdiff : t (k + 1) - t k = (b - a) / N := by
    simp only [t, Nat.cast_add, Nat.cast_one]
    ring
  have htstep : t (k + 1) - t k < δ := by rw [hdiff]; exact hstep
  exact (sub_le_sub_right hx.2 _).trans_lt htstep

private theorem const_on_convex_of_hasDerivAt_zero {f : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hf : ∀ s ∈ I, HasDerivAt f 0 s)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : f x = f y := by
  have hle : ‖f y - f x‖ ≤ (0 : ℝ) * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun s hs => by simpa using (hf s hs).hasFDerivAt.hasFDerivWithinAt)
      (fun _ _ => by simp) hI hx hy
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle.symm

/-- The transported frame in a chart has the prescribed geodesic velocity
column, and all of its column pairings are constant. -/
theorem exists_chart_parallel_frame {γ : ℝ → M} {a b r : ℝ} {i : ι}
    (hr : r ∈ Icc a b) (hγ : A.NullArc γ a b)
    (hmap : MapsTo γ (Icc a b) (A.coord i).source)
    {E₀ : Matrix (Fin 4) (Fin 4) ℝ} (he : E₀.det ≠ 0)
    (hvel : E₀.col 0 = deriv (A.coord i ∘ γ) r) :
    let c := A.coord i ∘ γ
    let g := A.atlas.chart i
    ∃ E : ℝ → Matrix (Fin 4) (Fin 4) ℝ, E r = E₀ ∧
      (∀ t ∈ Icc a b, (E t).det ≠ 0 ∧ (E t).col 0 = deriv c t) ∧
      (∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun u => (E u).col j)
        (parallelCoeff g c t *ᵥ (E t).col j) t) ∧
      ∀ t ∈ Icc a b, ∀ i j,
        g.inner (c t) ((E t).col i) ((E t).col j) = g.inner (c r) (E₀.col i) (E₀.col j) := by
  intro c g
  have hsmooth : g.IsSmooth 1 :=
    fun k l => (A.atlas.smooth_chart i k l).of_le (by norm_num)
  have hdom : MapsTo c (Icc a b) g.domain := by
    intro t ht
    show A.coord i (γ t) ∈ (A.atlas.chart i).domain
    rw [← A.target]
    exact (A.coord i).map_source (hmap ht)
  have hc (t) (ht : t ∈ Icc a b) : ContDiffAt ℝ 2 c t := (hγ t ht).2 i (hmap ht) |>.1
  have hv (t) (ht : t ∈ Icc a b) : HasDerivAt (deriv c)
      (parallelCoeff g c t *ᵥ deriv c t) t :=
    velocity_parallel (hc t ht) ((hγ t ht).2 i (hmap ht)).2.1
  have hcoef := parallelCoeff_continuousOn hsmooth hdom hc
  obtain ⟨E, hE, hdet, hD⟩ := exists_fundamental_matrix hr hcoef he
  have hcol (t) (ht : t ∈ Icc a b) (j : Fin 4) :
      HasDerivAt (fun u => (E u).col j) (parallelCoeff g c t *ᵥ (E t).col j) t :=
    hasDerivAt_pi.mpr (fun k => hD t ht k j)
  have hV := matrix_solution_unique hcoef (fun t ht => hcol t ht 0) hv hr
    (hE ▸ hvel)
  refine ⟨E, hE, fun t ht => ⟨hdet t ht, hV ht⟩, hcol, ?_⟩
  intro t ht j k
  rw [← hE]
  exact const_on_convex_of_hasDerivAt_zero (convex_Icc a b)
    (fun s hs => parallel_inner_hasDerivAt hsmooth (hdom hs)
      ((hc s hs).differentiableAt (by norm_num)) (hcol s hs j) (hcol s hs k)) ht hr

/-- A frame on a prescribed chart subdivision. Adjacent pieces agree in
tangent coordinates and the Gram matrix is the one at the initial point. -/
theorem exists_subdivision_parallel_frame {γ : ℝ → M} {a b : ℝ} {N : ℕ}
    (hγ : A.NullArc γ a b) (hN : 0 < N) {t : ℕ → ℝ} (hmono : Monotone t)
    (hzero : t 0 = a) (hend : t N = b) {i : ℕ → ι}
    (hmap : ∀ k < N, MapsTo γ (Icc (t k) (t (k + 1))) (A.coord (i k)).source)
    {E₀ : Matrix (Fin 4) (Fin 4) ℝ} (he : E₀.det ≠ 0)
    (hvel : E₀.col 0 = deriv (A.coord (i 0) ∘ γ) (t 0)) :
    ∃ F : ℕ → ℝ → Matrix (Fin 4) (Fin 4) ℝ,
      F 0 (t 0) = E₀ ∧
      (∀ k < N, ∀ s ∈ Icc (t k) (t (k + 1)),
        (F k s).det ≠ 0 ∧ (F k s).col 0 = deriv (A.coord (i k) ∘ γ) s ∧
        (∀ j, HasDerivAt (fun u => (F k u).col j)
          (parallelCoeff (A.atlas.chart (i k)) (A.coord (i k) ∘ γ) s *ᵥ (F k s).col j) s) ∧
        ∀ j l, (A.atlas.chart (i k)).inner (A.coord (i k) (γ s))
          ((F k s).col j) ((F k s).col l) =
          (A.atlas.chart (i 0)).inner (A.coord (i 0) (γ (t 0))) (E₀.col j) (E₀.col l)) ∧
      ∀ k, k + 1 < N → F (k + 1) (t (k + 1)) =
        A.tangentJacobian (i k) (i (k + 1)) (γ (t (k + 1))) * F k (t (k + 1)) := by
  classical
  let B := Matrix (Fin 4) (Fin 4) ℝ
  let Piece (F : ℕ → ℝ → B) (k : ℕ) : Prop :=
    ∀ s ∈ Icc (t k) (t (k + 1)),
      (F k s).det ≠ 0 ∧ (F k s).col 0 = deriv (A.coord (i k) ∘ γ) s ∧
      (∀ j, HasDerivAt (fun u => (F k u).col j)
        (parallelCoeff (A.atlas.chart (i k)) (A.coord (i k) ∘ γ) s *ᵥ (F k s).col j) s) ∧
      ∀ j l, (A.atlas.chart (i k)).inner (A.coord (i k) (γ s))
        ((F k s).col j) ((F k s).col l) =
        (A.atlas.chart (i 0)).inner (A.coord (i 0) (γ (t 0))) (E₀.col j) (E₀.col l)
  let Seam (F : ℕ → ℝ → B) (k : ℕ) : Prop :=
    F (k + 1) (t (k + 1)) =
      A.tangentJacobian (i k) (i (k + 1)) (γ (t (k + 1))) * F k (t (k + 1))
  have htime (k : ℕ) : t k ≤ t (k + 1) := hmono (Nat.le_succ _)
  have hsub (k : ℕ) (hk : k < N) : Icc (t k) (t (k + 1)) ⊆ Icc a b := by
    apply Icc_subset_Icc
    · rw [← hzero]; exact hmono (Nat.zero_le _)
    · rw [← hend]; exact hmono (Nat.succ_le_of_lt hk)
  have extend : ∀ m < N, ∃ F, F 0 (t 0) = E₀ ∧
      (∀ k ≤ m, Piece F k) ∧ (∀ k < m, Seam F k) := by
    intro m
    induction m with
    | zero =>
      intro hm
      obtain ⟨E, hE, hdet, hD, hinner⟩ := A.exists_chart_parallel_frame
        ⟨le_rfl, htime 0⟩ (fun s hs => hγ s (hsub 0 hm hs)) (hmap 0 hm) he hvel
      refine ⟨fun _ => E, hE, ?_, fun k hk => (Nat.not_lt_zero k hk).elim⟩
      intro k hk
      have hk' := Nat.eq_zero_of_le_zero hk
      subst k
      exact fun s hs => ⟨(hdet s hs).1, (hdet s hs).2, hD s hs, hinner s hs⟩
    | succ m ih =>
      intro hm
      have hm' : m < N := (Nat.lt_succ_self m).trans hm
      obtain ⟨F, hF, hp, hS⟩ := ih hm'
      let r := t (m + 1)
      have hr : r ∈ Icc (t m) (t (m + 1)) := ⟨htime m, le_rfl⟩
      have hr' : r ∈ Icc (t (m + 1)) (t (m + 1 + 1)) := ⟨le_rfl, htime (m + 1)⟩
      have hleft := hmap m hm' hr
      have hright := hmap (m + 1) hm hr'
      have hreg := hγ r (hsub m hm' hr)
      let J := A.tangentJacobian (i m) (i (m + 1)) (γ r)
      have hcol (j : Fin 4) : (J * F m r).col j = J *ᵥ (F m r).col j := by
        rfl
      obtain ⟨E, hE, hdet, hD, hinner⟩ := A.exists_chart_parallel_frame
        hr' (fun s hs => hγ s (hsub (m + 1) hm hs)) (hmap (m + 1) hm)
        (E₀ := J * F m r)
        (by
          rw [Matrix.det_mul]
          exact mul_ne_zero (A.tangentJacobian_det_ne_zero hleft hright) (hp m le_rfl r hr).1)
        (by
          rw [hcol, (hp m le_rfl r hr).2.1]
          exact A.tangentJacobian_velocity hreg.1 hleft hright
            ((hreg.2 _ hleft).1.differentiableAt (by norm_num))
            ((hreg.2 _ hright).1.differentiableAt (by norm_num)))
      let F' := Function.update F (m + 1) E
      have hstay (k : ℕ) (hk : k ≤ m) : F' k = F k :=
        Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hk)) _ _
      have hnew : F' (m + 1) = E := Function.update_self _ _ _
      refine ⟨F', by rw [hstay 0 (Nat.zero_le _)]; exact hF, ?_, ?_⟩
      · intro k hk
        rcases Nat.eq_or_lt_of_le hk with rfl | hkm
        · intro s hs
          rw [hnew]
          refine ⟨(hdet s hs).1, (hdet s hs).2, hD s hs, fun j l => ?_⟩
          have hpair := hinner s hs j l
          simp only [Function.comp_apply] at hpair
          rw [hpair, hcol, hcol]
          exact (A.tangentJacobian_inner hleft hright _ _).trans ((hp m le_rfl r hr).2.2.2 j l)
        · simpa only [Piece, hstay k (Nat.le_of_lt_succ hkm)] using hp k (Nat.le_of_lt_succ hkm)
      · intro k hk
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with hkm | hkm
        · subst k
          unfold Seam
          rw [hnew, hstay m le_rfl]
          exact hE
        · simpa only [Seam, hstay k hkm.le, hstay (k + 1) (Nat.succ_le_of_lt hkm)] using hS k hkm
  obtain ⟨F, hF, hp, hs⟩ := extend (N - 1) (by omega)
  exact ⟨F, hF, fun k hk => hp k (by omega), fun k hk => hs k (by omega)⟩

/-- Compactness supplies a finite chart cover by consecutive closed pieces of
the null arc, with the initial frame transferred from any starting chart. -/
theorem exists_compact_arc_parallel_frame {γ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hγ : A.NullArc γ a b) {p : ι}
    (hp : γ a ∈ (A.coord p).source)
    {E₀ : Matrix (Fin 4) (Fin 4) ℝ} (he : E₀.det ≠ 0)
    (hvel : E₀.col 0 = deriv (A.coord p ∘ γ) a) :
    ∃ (N : ℕ) (t : ℕ → ℝ) (i : ℕ → ι) (F : ℕ → ℝ → Matrix (Fin 4) (Fin 4) ℝ),
      0 < N ∧ Monotone t ∧ t 0 = a ∧ t N = b ∧
      F 0 a = A.tangentJacobian p (i 0) (γ a) * E₀ ∧
      (∀ k < N, MapsTo γ (Icc (t k) (t (k + 1))) (A.coord (i k)).source) ∧
      (∀ k < N, ∀ s ∈ Icc (t k) (t (k + 1)),
        (F k s).det ≠ 0 ∧ (F k s).col 0 = deriv (A.coord (i k) ∘ γ) s ∧
        (∀ c, HasDerivAt (fun v => (F k v).col c)
          (parallelCoeff (A.atlas.chart (i k)) (A.coord (i k) ∘ γ) s *ᵥ (F k s).col c) s) ∧
        ∀ j l, (A.atlas.chart (i k)).inner (A.coord (i k) (γ s))
          ((F k s).col j) ((F k s).col l) =
          (A.atlas.chart p).inner (A.coord p (γ a)) (E₀.col j) (E₀.col l)) ∧
      ∀ k, k + 1 < N → F (k + 1) (t (k + 1)) =
        A.tangentJacobian (i k) (i (k + 1)) (γ (t (k + 1))) * F k (t (k + 1)) := by
  classical
  obtain ⟨N, t, hN, hmono, ht0, htN, hsub⟩ :=
    A.exists_chart_subdivision hab (fun s hs => (hγ s hs).1)
  let i (k : ℕ) : ι := if h : k < N then (hsub k h).choose else p
  have hmap (k : ℕ) (hk : k < N) : MapsTo γ (Icc (t k) (t (k + 1))) (A.coord (i k)).source := by
    simpa only [i, dite_eq_left hk] using (hsub k hk).choose_spec
  have ha' : a ∈ Icc (t 0) (t (0 + 1)) := ⟨ht0.le, by rw [← ht0]; exact hmono (Nat.zero_le _)⟩
  have hfirst := hmap 0 hN ha'
  let J := A.tangentJacobian p (i 0) (γ a)
  have hdet : (J * E₀).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (A.tangentJacobian_det_ne_zero hp hfirst) he
  have hcol (j : Fin 4) : (J * E₀).col j = J *ᵥ E₀.col j := rfl
  have hstart : (J * E₀).col 0 = deriv (A.coord (i 0) ∘ γ) (t 0) := by
    rw [ht0, hcol, hvel]
    have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
    exact A.tangentJacobian_velocity (hγ a ha).1 hp hfirst
      (((hγ a ha).2 _ hp).1.differentiableAt (by norm_num))
      (((hγ a ha).2 _ hfirst).1.differentiableAt (by norm_num))
  obtain ⟨F, hF, hP, hS⟩ :=
    A.exists_subdivision_parallel_frame hγ hN hmono ht0 htN hmap hdet hstart
  rw [ht0] at hF
  refine ⟨N, t, i, F, hN, hmono, ht0, htN, hF, hmap, ?_, hS⟩
  intro k hk s hs
  obtain ⟨hdet', hvel', hD, hinner⟩ := hP k hk s hs
  refine ⟨hdet', hvel', hD, fun j l => ?_⟩
  rw [hinner j l, ht0, hcol, hcol]
  exact A.tangentJacobian_inner hp hfirst _ _

/-- The interval intersections give a common refinement of two subdivisions.
On each intersection the transported frames represent the same tangent vectors. -/
theorem subdivisions_frames_eq {γ : ℝ → M} {a b : ℝ} {N L : ℕ}
    (hγ : A.NullArc γ a b) {t u : ℕ → ℝ} (ht : Monotone t) (hu : Monotone u)
    (ht0 : t 0 = a) (hu0 : u 0 = a) (htN : t N = b) (_huL : u L = b)
    {i j : ℕ → ι} {F G : ℕ → ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    (hi : ∀ k < N, MapsTo γ (Icc (t k) (t (k + 1))) (A.coord (i k)).source)
    (hj : ∀ l < L, MapsTo γ (Icc (u l) (u (l + 1))) (A.coord (j l)).source)
    (hF : ∀ k < N, ∀ s ∈ Icc (t k) (t (k + 1)), ∀ c,
      HasDerivAt (fun v => (F k v).col c)
        (parallelCoeff (A.atlas.chart (i k)) (A.coord (i k) ∘ γ) s *ᵥ (F k s).col c) s)
    (hG : ∀ l < L, ∀ s ∈ Icc (u l) (u (l + 1)), ∀ c,
      HasDerivAt (fun v => (G l v).col c)
        (parallelCoeff (A.atlas.chart (j l)) (A.coord (j l) ∘ γ) s *ᵥ (G l s).col c) s)
    (hsF : ∀ k, k + 1 < N → F (k + 1) (t (k + 1)) =
      A.tangentJacobian (i k) (i (k + 1)) (γ (t (k + 1))) * F k (t (k + 1)))
    (hsG : ∀ l, l + 1 < L → G (l + 1) (u (l + 1)) =
      A.tangentJacobian (j l) (j (l + 1)) (γ (u (l + 1))) * G l (u (l + 1)))
    (hinit : A.tangentJacobian (i 0) (j 0) (γ a) * F 0 a = G 0 a) :
    ∀ k < N, ∀ l < L, ∀ s ∈ Icc (t k) (t (k + 1)) ∩ Icc (u l) (u (l + 1)),
      A.tangentJacobian (i k) (j l) (γ s) * F k s = G l s := by
  have hsub (k : ℕ) (hk : k < N) : Icc (t k) (t (k + 1)) ⊆ Icc a b := by
    apply Icc_subset_Icc
    · rw [← ht0]; exact ht (Nat.zero_le _)
    · rw [← htN]; exact ht (Nat.succ_le_of_lt hk)
  have hlocal (k l : ℕ) (hk : k < N) (hl : l < L) {r : ℝ}
      (hri : r ∈ Icc (t k) (t (k + 1))) (hrj : r ∈ Icc (u l) (u (l + 1)))
      (hstart : A.tangentJacobian (i k) (j l) (γ r) * F k r = G l r) :
      ∀ s ∈ Icc (t k) (t (k + 1)) ∩ Icc (u l) (u (l + 1)),
        A.tangentJacobian (i k) (j l) (γ s) * F k s = G l s := by
    intro s hs
    have hsi : Icc (max (t k) (u l)) (min (t (k + 1)) (u (l + 1))) ⊆
        Icc (t k) (t (k + 1)) := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have hsj : Icc (max (t k) (u l)) (min (t (k + 1)) (u (l + 1))) ⊆
        Icc (u l) (u (l + 1)) := Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
    have hr : r ∈ Icc (max (t k) (u l)) (min (t (k + 1)) (u (l + 1))) :=
      ⟨max_le hri.1 hrj.1, le_min hri.2 hrj.2⟩
    ext row col
    have h := A.parallel_overlap_unique (u := fun v => (F k v).col col)
      (w := fun v => (G l v).col col) hr
      (fun v hv => (hγ v (hsub k hk (hsi hv))).1)
      (fun v hv => hi k hk (hsi hv)) (fun v hv => hj l hl (hsj hv))
      (fun v hv => ((hγ v (hsub k hk (hsi hv))).2 _ (hi k hk (hsi hv))).1.differentiableAt
        (by norm_num))
      (fun v hv => ((hγ v (hsub k hk (hsi hv))).2 _ (hj l hl (hsj hv))).1)
      (fun v hv => hF k hk v (hsi hv) col) (fun v hv => hG l hl v (hsj hv) col)
      (congrArg (fun B => Matrix.col B col) hstart)
    exact congrFun (h ⟨max_le hs.1.1 hs.2.1, le_min hs.1.2 hs.2.2⟩) row
  have hind (n : ℕ) : ∀ k l, k + l = n → k < N → l < L →
      ∀ s ∈ Icc (t k) (t (k + 1)) ∩ Icc (u l) (u (l + 1)),
        A.tangentJacobian (i k) (j l) (γ s) * F k s = G l s := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro k l hn hk hl s hs
      have hleft (m : ℕ) (hm : m + 1 = k) (hord : u l ≤ t k) :
          A.tangentJacobian (i k) (j l) (γ s) * F k s = G l s := by
        subst k
        have hri : t (m + 1) ∈ Icc (t (m + 1)) (t (m + 1 + 1)) := ⟨le_rfl, ht (Nat.le_succ _)⟩
        have hrj : t (m + 1) ∈ Icc (u l) (u (l + 1)) := ⟨hord, hs.1.1.trans hs.2.2⟩
        have hrm : t (m + 1) ∈ Icc (t m) (t (m + 1)) := ⟨ht (Nat.le_succ _), le_rfl⟩
        have hmN : m < N := by omega
        apply hlocal (m + 1) l hk hl hri hrj _ s hs
        rw [hsF m hk, ← Matrix.mul_assoc, A.tangentJacobian_comp
          (hi m hmN hrm) (hi (m + 1) hk hri) (hj l hl hrj)]
        exact ih (m + l) (by omega) m l rfl hmN hl _ ⟨hrm, hrj⟩
      have hright (m : ℕ) (hm : m + 1 = l) (hord : t k ≤ u l) :
          A.tangentJacobian (i k) (j l) (γ s) * F k s = G l s := by
        subst l
        have hri : u (m + 1) ∈ Icc (t k) (t (k + 1)) := ⟨hord, hs.2.1.trans hs.1.2⟩
        have hrj : u (m + 1) ∈ Icc (u (m + 1)) (u (m + 1 + 1)) := ⟨le_rfl, hu (Nat.le_succ _)⟩
        have hrm : u (m + 1) ∈ Icc (u m) (u (m + 1)) := ⟨hu (Nat.le_succ _), le_rfl⟩
        have hmL : m < L := by omega
        apply hlocal k (m + 1) hk hl hri hrj _ s hs
        rw [hsG m hl, ← ih (k + m) (by omega) k m rfl hk hmL _ ⟨hri, hrm⟩,
          ← Matrix.mul_assoc, A.tangentJacobian_comp
            (hi k hk hri) (hj m hmL hrm) (hj (m + 1) hl hrj)]
      cases k with
      | zero =>
        cases l with
        | zero =>
          have hri : a ∈ Icc (t 0) (t (0 + 1)) := ⟨ht0.le, by rw [← ht0]; exact ht (Nat.zero_le _)⟩
          have hrj : a ∈ Icc (u 0) (u (0 + 1)) := ⟨hu0.le, by rw [← hu0]; exact hu (Nat.zero_le _)⟩
          exact hlocal 0 0 hk hl hri hrj hinit s hs
        | succ m =>
          exact hright m rfl (by rw [ht0, ← hu0]; exact hu (Nat.zero_le _))
      | succ k =>
        cases l with
        | zero =>
          exact hleft k rfl (by rw [hu0, ← ht0]; exact ht (Nat.zero_le _))
        | succ l =>
          rcases le_total (u (l + 1)) (t (k + 1)) with h | h
          · exact hleft k rfl h
          · exact hright l rfl h
  exact fun k hk l hl => hind (k + l) k l rfl hk hl

end PseudoRiemannian.Penrose.SpacetimeAtlas
