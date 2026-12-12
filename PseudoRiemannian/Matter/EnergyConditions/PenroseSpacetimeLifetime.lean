import PseudoRiemannian.Matter.EnergyConditions.PenroseChronology
import PseudoRiemannian.Matter.EnergyConditions.PenroseSplitAtlas

/-! # Returning the incomplete geodesic to the original spacetime -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)
  {X : Type*} [TopologicalSpace X] (e : (ℝ × X) ≃ₜ M)
  {S : Type*} [TopologicalSpace S] {L : Surface (A.pullback e) S}

/-- The affine ray is defined through every strictly earlier parameter,
but no directed affine null arc through its finite endpoint extends it. -/
def IncompleteAt (p : M) (T : ℝ) : Prop :=
  ∃ γ : ℝ → M, γ 0 = p ∧ (∀ t ∈ Ico 0 T, A.NullArc γ 0 t) ∧
    ¬ ∃ η : ℝ → M, A.NullArc η 0 T ∧ EqOn η γ (Ico 0 T)

/-- Retain the initial velocity in the chart used to specify the normal. -/
def IncompleteFrom (p : M) (i : ι) (v : Fin 4 → ℝ) (T : ℝ) : Prop :=
  ∃ γ : ℝ → M, γ 0 = p ∧ HasDerivAt (A.coord i ∘ γ) v 0 ∧
    (∀ t ∈ Ico 0 T, A.NullArc γ 0 t) ∧
    ¬ ∃ η : ℝ → M, A.NullArc η 0 T ∧ EqOn η γ (Ico 0 T)

theorem IncompleteFrom.incompleteAt {p : M} {i : ι} {v : Fin 4 → ℝ} {T : ℝ}
    (h : A.IncompleteFrom p i v T) : A.IncompleteAt p T := by
  obtain ⟨γ,hp,_,hr,hm⟩ := h
  exact ⟨γ,hp,hr,hm⟩

theorem incomplete_from_lifetime (I : L.InitialNormals) {θ : S × Bool → ℝ}
    (h : I.FiniteLifetime θ) :
    ∃ a, ∃ T ∈ Ioc 0 (-2 / θ a),
      A.IncompleteFrom (e (L.embed a.1)) (I.data.index a) (I.data.vel a) T := by
  obtain ⟨a,T,hT,γ,hγ,hmax,_⟩ := h
  have hz : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl,hT.1⟩
  have hi := (hγ 0 hz).1
  refine ⟨a,T,hT,e ∘ γ,congrArg e hi.1,hi.2.1,
    fun t ht => (A.nullArc_iff e γ 0 t).mp (hγ t ht).2, ?_⟩
  rintro ⟨η,hη,he⟩
  let β := e.symm ∘ η
  have he' : EqOn β γ (Ico 0 T) := by
    intro t ht
    exact (congrArg e.symm (he ht)).trans (e.symm_apply_apply _)
  have hb : (A.pullback e).NullArc β 0 T := by
    rw [A.nullArc_iff, show e ∘ β = η from funext fun _ => e.apply_symm_apply _]
    exact hη
  have h0 := (he' hz).trans hi.1
  have hx := ((hb 0 ⟨le_rfl,hT.1.le⟩).2 (I.data.index a) (h0.symm ▸ I.data.source a)).1
  apply hmax T le_rfl β
  refine ⟨h0, ?_, ?_⟩
  · have hd := (hx.differentiableAt (by norm_num)).hasDerivAt
    have hu : UniqueDiffWithinAt ℝ (Icc 0 (T/2)) 0 :=
      uniqueDiffOn_Icc (by linarith [hT.1] : (0:ℝ) < T/2) 0 ⟨le_rfl,by linarith [hT.1]⟩
    have hder := hi.2.1.hasDerivWithinAt (s := Icc 0 (T/2))
    have hder' : HasDerivWithinAt ((A.pullback e).coord (I.data.index a) ∘ β)
        (I.data.vel a) (Icc 0 (T/2)) 0 :=
      hder.congr (fun t ht => congrArg _ (he' ⟨ht.1, by linarith [ht.2,hT.1]⟩))
        (congrArg _ (he' hz))
    exact (hu.eq_deriv _ hd.hasDerivWithinAt hder') ▸ hd
  · intro r hr
    refine ⟨(hb r hr).1, fun i hi' => ?_⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (hb r hr).2 i hi'
    exact ⟨h₁,h₂,h₃,h₄.ne_zero⟩

theorem incomplete_of_lifetime (I : L.InitialNormals) {θ : S × Bool → ℝ}
    (h : I.FiniteLifetime θ) :
    ∃ a, ∃ T ∈ Ioc 0 (-2 / θ a), A.IncompleteAt (e (L.embed a.1)) T := by
  obtain ⟨a,T,hT,hγ⟩ := A.incomplete_from_lifetime e I h
  exact ⟨a,T,hT,hγ.incompleteAt⟩

end PseudoRiemannian.Penrose.SpacetimeAtlas
