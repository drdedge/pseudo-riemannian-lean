import PseudoRiemannian.Matter.EnergyConditions.PenroseAdapted
import PseudoRiemannian.Matter.EnergyConditions.PenroseScreenEdge

/-! # Constructing the null frame and the traced boundary data in an adapted chart -/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}

open scoped Matrix

namespace Surface.InitialNormals

variable (I : L.InitialNormals) {a : S × Bool} {γ : ℝ → ℝ × X} {T : ℝ}

/-- The change of chart preserves the affinely normalized initial tangent. -/
theorem initial_velocity_chart (h : I.data.Segment a γ T) (hT : 0 ≤ T)
    {i : ι} (hi : L.embed a.1 ∈ (A.coord i).source) :
    deriv (A.coord i ∘ γ) 0 =
      jacobian (A.atlas.transition (L.index a.1) i).toFun (L.point a.1) *ᵥ I.data.vel a := by
  have h0 : γ 0 = L.embed a.1 := h.1
  have hj : γ 0 ∈ (A.coord (L.index a.1)).source := by
    rw [h0]; exact L.inside _ (L.centre _)
  have hq := h.2.2 0 (left_mem_Icc.mpr hT)
  have hd : deriv (A.coord (L.index a.1) ∘ γ) 0 = I.data.vel a := h.2.1.deriv
  have he := (A.change_velocity hq.1 hj (by rw [h0]; exact hi : γ 0 ∈ (A.coord i).source)
    ((hq.2 _ hj).1.of_le (by norm_num))).2
  rw [hd,Function.comp_apply,h0] at he
  exact he

private theorem edge_mem {s : S} {i : ι} {p : ℝ → V} (l : Fin 2)
    (hi : L.embed s ∈ (A.coord i).source)
    (he : p =ᶠ[𝓝 0] fun t => A.coord i (L.embed ((L.patch s).symm
      (L.patch s s + t • Pi.single l (1 : ℝ))))) :
    ∀ᶠ u in 𝓝 (0 : ℝ), (A.coord i).symm (p u) ∈ range L.embed := by
  let f : ℝ → B := fun t => L.patch s s + t • Pi.single l (1 : ℝ)
  let c := L.embed ∘ (L.patch s).symm ∘ f
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  have hs : f 0 ∈ (L.patch s).target := by
    simpa [f] using (L.patch s).map_source (L.centre s)
  have hc : ContinuousAt c 0 := L.embedding.continuous.continuousAt.comp
    (((L.patch s).continuousAt_symm hs).comp hf)
  have h0 : c 0 ∈ (A.coord i).source := by simpa [c,f,L.centre s] using hi
  filter_upwards [he, hc ((A.coord i).open_source.mem_nhds h0)] with t ht hmem
  rw [ht]
  change (A.coord i).symm (A.coord i (c t)) ∈ range L.embed
  rw [(A.coord i).left_inv hmem]
  exact mem_range_self _

private theorem edge_second {p : ℝ → V} (hp : ContDiff ℝ 3 p) :
    HasDerivAt (deriv p) (deriv (deriv p) 0) 0 := by
  have h : ContDiff ℝ 1 (deriv p) := (hp.of_le (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 3)).deriv'
  exact (h.differentiable one_ne_zero _).hasDerivAt

/-- No screen, transverse variation, metric dual or surface-acceleration
identity is required from the adapted-chart hypothesis. -/
theorem fermi_edges_of_adapted (hL : L.RegularThree)
    (h : I.data.Segment a γ T) (hT : 0 ≤ T) (had : A.Adapted γ T) :
    ∃ F : I.Fermi a γ T, ∀ j, F.p j =ᶠ[𝓝 0] fun t =>
      A.coord F.i (L.embed ((L.patch a.1).symm
        (L.patch a.1 a.1 + t • Pi.single j (1 : ℝ)))) := by
  obtain ⟨i,hi,hr,hflat⟩ := had
  have h0 : γ 0 = L.embed a.1 := h.1
  have hix : L.embed a.1 ∈ (A.coord i).source := h0 ▸ hi 0 (left_mem_Icc.mpr hT)
  let j := L.index a.1
  let z := L.point a.1
  let x := A.coord i (L.embed a.1)
  let g := A.atlas.chart j
  let G := A.atlas.chart i
  let τ := A.atlas.transition j i
  let J := jacobian τ.toFun z
  let v := I.data.vel a
  let w := I.field a.1 (!a.2) a.1
  let c := g.inner z v w
  have hneg : c < 0 := I.transverse a.1 a.2
  have hov : z ∈ τ.overlap := A.overlap _ _ _ (L.inside _ (L.centre _)) hix
  have he : τ.toFun z = x := A.change _ _ _ (L.inside _ (L.centre _)) hix
  have hh (u b : V) : G.inner x (J *ᵥ u) (J *ᵥ b) = g.inner z u b := by
    rw [← he]
    exact SplitAtlas.inner_mulVec_transition τ hov u b
  have hvel : deriv (A.coord i ∘ γ) 0 = J *ᵥ v := I.initial_velocity_chart h hT hix
  have hflat' : ∀ t ∈ Icc 0 T, ∀ᶠ u in 𝓝 t, G.val (x + u • (J *ᵥ v)) = G.val x ∧
      ∀ α μ ν, G.christoffel α μ ν (x + u • (J *ᵥ v)) = 0 := by
    rw [h0,hvel] at hflat
    exact hflat
  have hz : ∀ α μ ν, G.christoffel α μ ν x = 0 := by
    simpa using (hflat' 0 (left_mem_Icc.mpr hT)).self_of_nhds.2
  obtain ⟨p,hp,hedge,hd⟩ := L.chart_edges hL a.1 i hix
  refine ⟨⟨i,x,J *ᵥ v,c⁻¹ • (J *ᵥ w),fun l => J *ᵥ L.tangent a.1 a.1 l,p,
    fun l => deriv (deriv (p l)) 0, hi, ?_,hflat',?_,?_,?_,?_,?_,?_,hp,?_,?_,hd,?_,
    I.trace_eq_of_chart a i hix p hedge hz⟩,hedge⟩
  · rw [h0,hvel] at hr
    exact hr
  · change G.inner x (J *ᵥ v) (J *ᵥ v) = 0
    rw [hh]
    exact I.data.null a
  · apply MetricField.IsNull.smul
    change G.inner x (J *ᵥ w) (J *ᵥ w) = 0
    rw [hh]
    exact I.null _ _ _ (L.centre _)
  · exact (G.inner_smul_left x c⁻¹ (J *ᵥ w) (J *ᵥ v)).trans (by
      rw [hh,g.inner_symm (L.point_mem a.1) w v]
      exact inv_mul_cancel₀ hneg.ne)
  · intro l
    rw [hh, g.inner_symm (L.point_mem a.1)]
    exact I.normal a.1 a.2 _ (L.centre _) l
  · intro l
    refine (G.inner_smul_right x c⁻¹ _ _).trans ?_
    rw [hh,g.inner_symm (L.point_mem a.1)]
    exact mul_eq_zero_of_right _ (I.normal a.1 (!a.2) _ (L.centre _) l)
  · intro l m
    rw [hh]
    exact L.orthonormal a.1 l m
  · intro l
    simpa [x,L.centre a.1] using (hedge l).eq_of_nhds
  · exact fun l => edge_mem l hix (hedge l)
  · exact fun l => edge_second (hp l)

theorem fermi_of_adapted (hL : L.RegularThree)
    (h : I.data.Segment a γ T) (hT : 0 ≤ T) (had : A.Adapted γ T) :
    Nonempty (I.Fermi a γ T) := by
  obtain ⟨F,_⟩ := I.fermi_edges_of_adapted hL h hT had
  exact ⟨F⟩

end Surface.InitialNormals
end PseudoRiemannian.Penrose
