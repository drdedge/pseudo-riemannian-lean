import PseudoRiemannian.Matter.EnergyConditions.PenroseNextTube
import PseudoRiemannian.Solutions.Minkowski

/-! # A Fermi splice across a translated Minkowski chart -/

namespace PseudoRiemannian.Penrose

open Set
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)

private noncomputable def translatedAxis (d : V) : FermiJet (minkowski 3) where
  I := univ
  isOpen_I := isOpen_univ
  c t := FermiJet.axis t + d
  inside := fun _ _ => mem_univ _
  E _ := 1
  H _ _ _ _ := 0
  regular_c a := by
    change ContDiffOn ℝ 3 (fun t => FermiJet.axis t a + d a) univ
    have h : ContDiff ℝ 3 (fun t => FermiJet.axis t a) := by
      by_cases ha : a = 0
      · subst a
        rw [show (fun t : ℝ => FermiJet.axis t 0) = (id : ℝ → ℝ) from funext FermiJet.axis_zero]
        exact contDiff_id
      · simpa [FermiJet.axis, Pi.single_apply, ha] using
          (contDiff_const : ContDiff ℝ 3 (fun _ : ℝ => (0 : ℝ)))
    exact (h.add contDiff_const).contDiffOn
  regular_E _ _ := contDiffOn_const
  regular_H _ _ _ := contDiffOn_const
  basis _ _ := by simp
  velocity t _ a := by
    change HasDerivAt (fun s => FermiJet.axis s a + d a) ((1 : Matrix (Fin 4) (Fin 4) ℝ) a 0) t
    have h := (hasDerivAt_pi.mp (FermiJet.axis_hasDerivAt t) a).add_const (d a)
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h
  parallelFrame t _ a j := hasDerivAt_const t _
  connection t _ a i j := by simp [minkowski_christoffel_zero]

private noncomputable def translateEvent (d : V) : V ≃ₜ V where
  toFun x := x + d
  invFun x := x - d
  left_inv x := add_sub_cancel_right x d
  right_inv x := sub_add_cancel x d
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.sub continuous_const

private theorem jacobian_translateEvent (d x : V) :
    jacobian (translateEvent d) x = 1 := by
  ext a j
  change partialDeriv j (fun y : V => y a + d a) x = _
  rw [partialDeriv_add j (differentiableAt_apply _ _) (differentiableAt_const (d a)),
    partialDeriv_const, add_zero, partialDeriv_coord, Matrix.one_apply]

private noncomputable def translation (d : V) : ChartTransition (minkowski 3) (minkowski 3) where
  toFun := translateEvent d
  overlap := univ
  isOpen_overlap := isOpen_univ
  subset_domain := Subset.rfl
  mapsTo := fun _ _ => mem_univ _
  smooth := (contDiff_id.add contDiff_const : ContDiff ℝ 3 (fun x : V => x + d)).contDiffOn
  det_ne_zero x _ := by rw [jacobian_translateEvent, Matrix.det_one]; norm_num
  isometry x _ := by
    rw [jacobian_translateEvent, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rfl

/-- The target charts differ by a translation even though they represent
the same portion of the central axis. Both open ends use their original tube maps. -/
example :
    let d : V := FermiJet.axis 3
    (translation d).toFun 0 ≠ 0 ∧
    ∃ S : OpenPartialHomeomorph V V, ∃ ε > 0,
      (∀ t ∈ Icc (0 : ℝ) 1, Metric.ball (FermiJet.axis t) ε ⊆ S.source) ∧
      S (FermiJet.axis 0) = FermiJet.axis 0 ∧ S (FermiJet.axis 1) = FermiJet.axis 1 := by
  intro d
  let F := translatedAxis 0
  let G := translatedAxis (-d)
  have hinj (v : V) : Function.Injective (translatedAxis v).c := by
    intro s t he
    have hh := congrFun he 0
    change FermiJet.axis s 0 + v 0 = FermiJet.axis t 0 + v 0 at hh
    simpa using hh
  obtain ⟨P⟩ := G.exists_tube (T := 1) (subset_univ _) (hinj (-d)).injOn
  have htranslation : (translation d).toFun 0 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    change 0 + FermiJet.axis 3 0 = 0 at h0
    norm_num at h0
  have hL : (minkowski 3).domain ⊆ (OpenPartialHomeomorph.refl V).source := Subset.rfl
  have hc : EqOn F.c ((translation d).toFun ∘ G.c) (Icc (0 : ℝ) 1) := by
    intro t _
    change FermiJet.axis t + 0 = (FermiJet.axis t + -d) + d
    simp [add_assoc]
  have hE (t : ℝ) : F.E t = jacobian (translation d).toFun (G.c t) * G.E t := by
    change (1 : Matrix (Fin 4) (Fin 4) ℝ) = jacobian (translateEvent d) (G.c t) * 1
    rw [jacobian_translateEvent, Matrix.mul_one]
  obtain ⟨S, ε, hε, hb, hleft, hright, _, _⟩ :=
    FermiJet.exists_event_transition_splice (F := F) (G := G)
      (l := (1:ℝ) / 3) (r := (2:ℝ) / 3) (OpenPartialHomeomorph.refl V)
      (translateEvent d).toOpenPartialHomeomorph P (translation d)
      (minkowski_isSmooth 3 1) (minkowski_isSmooth 3 1)
      hL (fun _ _ => rfl) (by norm_num) isCompact_Icc (subset_univ _) P.visit
      (fun _ _ => mem_univ _) hc (fun t _ => hE t) (hinj 0).injOn
  refine ⟨htranslation, S, ε, hε, hb, ?_, ?_⟩
  · have he := hleft (x := FermiJet.axis 0) ⟨hb 0 (by norm_num) (Metric.mem_ball_self hε), by
      change FermiJet.axis 0 0 < 1 / 3
      norm_num⟩
    change S (FermiJet.axis 0) = F.tube (FermiJet.axis 0) at he
    rw [he, F.tube_axis]
    exact add_zero _
  · have he := hright (x := FermiJet.axis 1) ⟨hb 1 (by norm_num) (Metric.mem_ball_self hε), by
      change 2 / 3 < FermiJet.axis 1 0
      norm_num⟩
    change S (FermiJet.axis 1) = translateEvent d (G.tube (FermiJet.axis 1)) at he
    rw [he, G.tube_axis]
    change (FermiJet.axis 1 + -d) + d = FermiJet.axis 1
    simp [add_assoc]

end PseudoRiemannian.Penrose
