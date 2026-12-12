import PseudoRiemannian.NP.Invariance
import PseudoRiemannian.NP.Kerr
import PseudoRiemannian.NP.PPWave
import PseudoRiemannian.Basic.Bianchi
import PseudoRiemannian.Basic.WeylKretschmann
import PseudoRiemannian.Basic.RicciEinstein

/-!
# The Weyl tensor of a metric is Weyl-like in every orthonormal frame

`NP/Invariance.lean` proves the tetrad independence of `I` (up to orientation) and the exclusivity
of Petrov types D and N for any tensor `W` that is *Weyl-like in every `G`-orthonormal frame*
(`IsWeylLikeFor G W`). This module supplies that hypothesis for the Weyl tensor of a `C²` metric:

* `isWeylLikeFor_of_symm`: a tensor with the Riemann symmetries, first Bianchi identity and
  vanishing `G⁻¹`-trace is Weyl-like after pull-back along any `E` with `EᵀGE = η`.
* `MetricField.weyl_first_bianchi`: the first Bianchi identity for `weyl` (from the Riemann one).
* `MetricField.weylT_isWeylLikeFor`: hence `IsWeylLikeFor (g.val x) (g.weylT x)`.

Consequences at the metric level: `MetricField.invI_eq_or_eq_conj` (every null tetrad gives the
same `I` up to complex conjugation; which branch holds is fixed by the relative orientation of the
two tetrads' frames, see `NP/Invariance.lean`), `MetricField.IsPetrovD.not_petrovN` and
`MetricField.IsPetrovD.not_typeIII`. For Kerr: `kerr_invI_any_tetrad` (every null tetrad has
`I = 3M²/(r - ia cos θ)⁶` or its conjugate `3M²/(r + ia cos θ)⁶`), `kerr_not_isPetrovN` and
`kerr_not_isTypeIII`. For pp-waves: `ppWave_isPetrovN_or_isPetrovO`, `ppWave_not_isPetrovD`.
-/

namespace PseudoRiemannian

open NP Complex ComplexConjugate

namespace NP

variable {E : Fin 4 → Fin 4 → ℝ} {W : Tensor4}

private theorem fun4_ext {W W' : Tensor4} (h : ∀ α β μ ν, W α β μ ν = W' α β μ ν) : W = W' :=
  funext fun α => funext fun β => funext fun μ => funext fun ν => h α β μ ν

private theorem pull_anti1 (h : ∀ α β μ ν, W α β μ ν = -W β α μ ν) (a b c d : Fin 4) :
    pull E W a b c d = -pull E W b a c d := by
  conv_lhs => rw [fun4_ext h]
  simp only [pull, Fin.sum_univ_four]
  ring

private theorem pull_anti2 (h : ∀ α β μ ν, W α β μ ν = -W α β ν μ) (a b c d : Fin 4) :
    pull E W a b c d = -pull E W a b d c := by
  conv_lhs => rw [fun4_ext h]
  simp only [pull, Fin.sum_univ_four]
  ring

private theorem pull_pair (h : ∀ α β μ ν, W α β μ ν = W μ ν α β) (a b c d : Fin 4) :
    pull E W a b c d = pull E W c d a b := by
  conv_lhs => rw [fun4_ext h]
  simp only [pull, Fin.sum_univ_four]
  ring

private theorem pull_bianchi (h : ∀ α β μ ν, W α β μ ν + W α μ ν β + W α ν β μ = 0)
    (a b c d : Fin 4) :
    pull E W a b c d = -pull E W a c d b - pull E W a d b c := by
  have h' : ∀ α β μ ν, W α β μ ν = -W α μ ν β - W α ν β μ := fun α β μ ν => by
    linarith [h α β μ ν]
  conv_lhs => rw [fun4_ext h']
  simp only [pull, Fin.sum_univ_four]
  ring
/-- The diagonal sum `Σₐ ηₐₐ E_{αa} E_{μa}` is `(EηEᵀ)_{αμ}`. -/
private theorem sum_sig_eq_conjK (E : Fin 4 → Fin 4 → ℝ) (α μ : Fin 4) :
    ∑ a : Fin 4, sigDiag 3 (-1) a * E α a * E μ a = conjK E eta α μ := by
  simp only [conjK, Fin.sum_univ_four]
  simp [eta, etaMatrix, sigDiag]
  ring

/-- The `η`-trace of a pulled-back tensor, as a four-fold sum with the kernel `Σₐ ηₐₐ E E`. -/
private theorem trace_pull (E : Fin 4 → Fin 4 → ℝ) (W : Tensor4) (b d : Fin 4) :
    ∑ a : Fin 4, sigDiag 3 (-1) a * pull E W a b a d =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (∑ a : Fin 4, sigDiag 3 (-1) a * E α a * E μ a) * (E β b * E ν d * W α β μ ν) := by
  simp only [pull, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

private theorem sum_reorder (E : Fin 4 → Fin 4 → ℝ) (K : Matrix (Fin 4) (Fin 4) ℝ) (W : Tensor4)
    (b d : Fin 4) :
    ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, K α μ * (E β b * E ν d * W α β μ ν) =
      ∑ β : Fin 4, ∑ ν : Fin 4, E β b * E ν d *
        ∑ α : Fin 4, ∑ μ : Fin 4, K α μ * W α β μ ν := by
  simp only [Fin.sum_univ_four]
  ring
/-- **Weyl-likeness after pull-back.** A tensor with the Riemann symmetries, the first Bianchi
identity and vanishing `G⁻¹`-trace is Weyl-like in every `G`-orthonormal frame. -/
theorem isWeylLikeFor_of_symm {G : Matrix (Fin 4) (Fin 4) ℝ}
    (anti1 : ∀ α β μ ν, W α β μ ν = -W β α μ ν) (anti2 : ∀ α β μ ν, W α β μ ν = -W α β ν μ)
    (pair : ∀ α β μ ν, W α β μ ν = W μ ν α β)
    (bianchi : ∀ α β μ ν, W α β μ ν + W α μ ν β + W α ν β μ = 0)
    (trace : ∀ β ν, ∑ α : Fin 4, ∑ μ : Fin 4, G⁻¹ α μ * W α β μ ν = 0) :
    IsWeylLikeFor G W := by
  intro E hE
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_,
    fun b d => ?_⟩
  · exact pull_anti1 anti1 a b c d
  · exact pull_anti2 anti2 a b c d
  · exact pull_pair pair a b c d
  · linarith [pull_bianchi (E := E) bianchi a b c d]
  · rw [trace_pull]
    simp only [sum_sig_eq_conjK, conjK_eta_eq_inv hE]
    rw [sum_reorder]
    simp [trace]

end NP

namespace MetricField

variable (g : MetricField 4)

/-- **First Bianchi identity for the Weyl tensor**, from the Riemann one and the symmetry of the
metric and the Ricci tensor. -/
theorem weyl_first_bianchi {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (α β μ ν : Fin 4) :
    g.weyl α β μ ν x + g.weyl α μ ν β x + g.weyl α ν β μ x = 0 := by
  have hb := g.first_bianchi_lower hx α β μ ν
  have gs : ∀ i j : Fin 4, g.val x i j = g.val x j i := fun i j => ((g.symm x hx).apply j i)
  have rs := g.ricci_symm hx hg
  unfold weyl
  rw [rs ν β, rs μ ν, rs β μ, gs ν β, gs μ ν, gs β μ]
  linear_combination hb

/-- **The Weyl tensor of a `C²` metric is Weyl-like in every orthonormal frame.** -/
theorem weylT_isWeylLikeFor {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2) :
    IsWeylLikeFor (g.val x) (g.weylT x) :=
  NP.isWeylLikeFor_of_symm (fun α β μ ν => g.weyl_antisymm_first hx hg α β μ ν)
    (fun α β μ ν => g.weyl_antisymm_last α β μ ν x)
    (fun α β μ ν => g.weyl_pair_symm hx hg α β μ ν)
    (fun α β μ ν => g.weyl_first_bianchi hx hg α β μ ν)
    (fun β ν => g.weyl_trace_free hx hg (by norm_num) β ν)

/-- **Tetrad independence of `I` for a metric.** Any two null tetrads of `g` at `x` give the same
`I` of the Weyl tensor, up to complex conjugation (orientation). -/
theorem invI_eq_or_eq_conj {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (T T' : NullTetrad (g.val x)) :
    T'.invI (g.weylT x) = T.invI (g.weylT x) ∨ T'.invI (g.weylT x) = conj (T.invI (g.weylT x)) :=
  T.invI_eq_or_eq_conj_of_weylLikeFor (g.symm x hx) T' (g.weylT_isWeylLikeFor hx hg)

/-- **Petrov types D and N are exclusive** at every point of a `C²` metric. -/
theorem IsPetrovD.not_petrovN {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (hD : g.IsPetrovD x) : ¬ g.IsPetrovN x :=
  IsTypeD.not_typeN (g.symm x hx) (g.weylT_isWeylLikeFor hx hg) hD

/-- **Petrov types D and III are exclusive** at every point of a `C²` metric. -/
theorem IsPetrovD.not_typeIII {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (hD : g.IsPetrovD x) : ¬ IsTypeIII (g.val x) (g.weylT x) :=
  IsTypeD.not_typeIII (g.symm x hx) (g.weylT_isWeylLikeFor hx hg) hD

end MetricField

/-- **Kerr, any tetrad:** every null tetrad of Kerr at a point of `kerrDomain` gives
`I = 3M²/(r - ia cos θ)⁶` or its complex conjugate (which one is fixed by the orientation of the
tetrad's frame relative to the Carter frame; see `NullTetrad.invI_eq_of_frame_det_eq`). -/
theorem kerr_invI_any_tetrad (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (T : NullTetrad ((kerrMetric M a).val x)) :
    T.invI ((kerrMetric M a).weylT x) = 3 * (M : ℂ) ^ 2 / ((x 1 : ℂ) - a * Real.cos (x 2) * I) ^ 6 ∨
    T.invI ((kerrMetric M a).weylT x) =
      conj (3 * (M : ℂ) ^ 2 / ((x 1 : ℂ) - a * Real.cos (x 2) * I) ^ 6) := by
  have hg : (kerrMetric M a).IsSmooth 2 := (kerrCoframe M a).metric_isSmooth (kerrCoframe_isSmooth M a)
  rw [← kerr_invI_closed M a hx]
  exact (kerrMetric M a).invI_eq_or_eq_conj hx hg (kerrNullTetrad M a hx) T

/-- **Kerr is not of type N** anywhere on `kerrDomain` (for `M ≠ 0`). -/
theorem kerr_not_isPetrovN {M : ℝ} (hM : M ≠ 0) (a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) : ¬ (kerrMetric M a).IsPetrovN x :=
  MetricField.IsPetrovD.not_petrovN _ hx
    ((kerrCoframe M a).metric_isSmooth (kerrCoframe_isSmooth M a)) (kerr_isPetrovD hM a hx)

/-- **Kerr is not of type III** anywhere on `kerrDomain` (for `M ≠ 0`). -/
theorem kerr_not_isTypeIII {M : ℝ} (hM : M ≠ 0) (a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) :
    ¬ IsTypeIII ((kerrMetric M a).val x) ((kerrMetric M a).weylT x) :=
  MetricField.IsPetrovD.not_typeIII _ hx
    ((kerrCoframe M a).metric_isSmooth (kerrCoframe_isSmooth M a)) (kerr_isPetrovD hM a hx)

section PPWave

variable {H : ℝ → ℝ → ℝ → ℝ} (hH : ContDiff ℝ 2 (ppWaveProfile H)) (p : Fin 4 → ℝ)
include hH

/-- **Every pp-wave point is of type N or O** (any `C²` profile, no field equation). -/
theorem ppWave_isPetrovN_or_isPetrovO : (ppWave H).IsPetrovN p ∨ (ppWave H).IsPetrovO p := by
  by_cases h : ppHess H 2 2 p - ppHess H 3 3 p ≠ 0 ∨ ppHess H 2 3 p + ppHess H 3 2 p ≠ 0
  · exact Or.inl (ppWave_isPetrovN hH h)
  · rw [not_or, not_not, not_not] at h
    exact Or.inr (ppWave_isPetrovO hH h.1 h.2)

/-- **No pp-wave point is of type D.** -/
theorem ppWave_not_isPetrovD : ¬ (ppWave H).IsPetrovD p := by
  intro hD
  rcases ppWave_isPetrovN_or_isPetrovO hH p with hN | hO
  · exact MetricField.IsPetrovD.not_petrovN _ (Set.mem_univ p) (ppWave_isSmooth hH) hD hN
  · exact IsTypeD.not_typeO hD hO

end PPWave

end PseudoRiemannian
