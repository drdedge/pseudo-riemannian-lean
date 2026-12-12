import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCompleteGlobal
import Mathlib.Dynamics.Flow

/-! # Jointly continuous flows from local solutions -/

open Set Function Filter
open scoped Topology

namespace PseudoRiemannian.Penrose.LocalSolution

variable {M : Type*} [TopologicalSpace M] (S : LocalSolution M)

/-- Global trajectories with the same initial value coincide. -/
theorem global_unique {f g : ℝ → M} (he : f 0 = g 0) (hf : ∀ t, S.atTime f t)
    (hg : ∀ t, S.atTime g t) : f = g := by
  ext t
  let r := |t| + 1
  have hr : 0 < r := by dsimp [r]; positivity
  exact S.unique (show 0 ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr, hr⟩) he
    (fun u _ => hf u) (fun u _ => hg u) (abs_lt.mp (by dsimp [r]; linarith))

/-- A real action that is jointly continuous near zero at every point is continuous.
All spatial time maps are continuous by propagation along connected time. -/
private theorem continuous_action (F : ℝ → M → M) (hzero : ∀ x, F 0 x = x)
    (hadd : ∀ t s x, F (t + s) x = F t (F s x))
    (hlocal : ∀ x, ∃ ε > (0 : ℝ), ∃ U, IsOpen U ∧ x ∈ U ∧
      ContinuousOn (uncurry F) (Ioo (-ε) ε ×ˢ U)) :
    Continuous (uncurry F) := by
  have hspace (x : M) (t : ℝ) : ContinuousAt (F t) x := by
    let G : Set ℝ := {t | ContinuousAt (F t) x}
    have hev (s : ℝ) : ∀ᶠ t in 𝓝 s, t ∈ G ↔ s ∈ G := by
      obtain ⟨ε, hε, U, hU, hxU, hcont⟩ := hlocal (F s x)
      have h₁ : ∀ᶠ t in 𝓝 s, t - s ∈ Ioo (-ε) ε :=
        (continuousAt_id.sub continuousAt_const) (isOpen_Ioo.mem_nhds
          (show s - s ∈ Ioo (-ε) ε by rw [sub_self]; exact ⟨neg_lt_zero.mpr hε, hε⟩))
      have h₂ : ∀ᶠ t in 𝓝 s, F t x ∈ U := by
        have hc := (hcont _ (show (0, F s x) ∈ Ioo (-ε) ε ×ˢ U from
          ⟨⟨neg_lt_zero.mpr hε, hε⟩, hxU⟩)).continuousAt
          ((isOpen_Ioo.prod hU).mem_nhds ⟨⟨neg_lt_zero.mpr hε, hε⟩, hxU⟩)
        let f (t : ℝ) := (t - s, F s x)
        have hf : ContinuousAt f s :=
          (continuousAt_id.sub continuousAt_const).prodMk continuousAt_const
        have hc' : ContinuousAt (uncurry F) (f s) := by simpa [f] using hc
        have he : uncurry F ∘ f = fun t => F t x := by
          ext t
          simp only [f, comp_apply, uncurry, ← hadd, sub_add_cancel]
        have hi : ContinuousAt (fun t => F t x) s := he ▸ hc'.comp hf
        exact hi (hU.mem_nhds hxU)
      filter_upwards [h₁, h₂] with t ht htx
      have hsp (u : ℝ) (y : M) (hu : u ∈ Ioo (-ε) ε) (hy : y ∈ U) : ContinuousAt (F u) y :=
        ((hcont _ (show (u, y) ∈ Ioo (-ε) ε ×ˢ U from ⟨hu, hy⟩)).continuousAt
          ((isOpen_Ioo.prod hU).mem_nhds ⟨hu, hy⟩)).comp
          (continuousAt_const.prodMk continuousAt_id)
      have hn : s - t ∈ Ioo (-ε) ε := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      constructor
      · intro hh
        have hi := (hsp (s - t) (F t x) hn htx).comp hh
        change ContinuousAt (F s) x
        exact (show F (s - t) ∘ F t = F s by
          funext y
          simp only [comp_apply, ← hadd, sub_add_cancel]) ▸ hi
      · intro hh
        have hi := (hsp (t - s) (F s x) ht hxU).comp hh
        change ContinuousAt (F t) x
        exact (show F (t - s) ∘ F s = F t by
          funext y
          simp only [comp_apply, ← hadd, sub_add_cancel]) ▸ hi
    have hG : IsClopen G := by
      refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr (fun s hs => ?_)),
        isOpen_iff_mem_nhds.mpr (fun s hs => ?_)⟩
      · exact (hev s).mono fun t ht => fun h => hs (ht.mp h)
      · exact (hev s).mono fun t ht => ht.mpr hs
    have hG0 : (0 : ℝ) ∈ G := by
      change ContinuousAt (F 0) x
      have hi : F 0 = id := funext hzero
      rw [hi]
      exact continuousAt_id
    change t ∈ G
    rw [hG.eq_univ ⟨0, hG0⟩]
    exact mem_univ t
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s, x⟩
  obtain ⟨ε, hε, U, hU, hxU, hcont⟩ := hlocal (F s x)
  have hc := (hcont _ (show (0, F s x) ∈ Ioo (-ε) ε ×ˢ U from
    ⟨⟨neg_lt_zero.mpr hε, hε⟩, hxU⟩)).continuousAt
    ((isOpen_Ioo.prod hU).mem_nhds ⟨⟨neg_lt_zero.mpr hε, hε⟩, hxU⟩)
  have hcomp : ContinuousAt (fun z : ℝ × M => (z.1 - s, F s z.2)) (s, x) :=
    (continuousAt_fst.sub continuousAt_const).prodMk ((hspace x s).comp continuousAt_snd)
  let g (z : ℝ × M) := (z.1 - s, F s z.2)
  have hc' : ContinuousAt (uncurry F) (g (s, x)) := by simpa [g] using hc
  have he : uncurry F ∘ g = uncurry F := by
    ext ⟨t, y⟩
    simp only [g, comp_apply, uncurry, ← hadd, sub_add_cancel]
  exact he ▸ hc'.comp (show ContinuousAt g (s, x) from hcomp)

/-- Complete trajectories assemble into a continuous real flow using local
joint dependence and invariance under time translation. -/
theorem exists_flow_of_exhaustion (ρ : M → ℝ) (hK : ∀ B, IsCompact {x | ρ x ≤ B})
    (hρ : ∀ {f t}, S.atTime f t → ∃ d, HasDerivAt (ρ ∘ f) d t ∧ |d| ≤ 1)
    (shift : ∀ f, (∀ t, S.atTime f t) → ∀ s t, S.atTime (fun u => f (u + s)) t)
    (local_flow : ∀ x, ∃ ε > (0 : ℝ), ∃ U, IsOpen U ∧ x ∈ U ∧
      ∃ F : ℝ → M → M, ContinuousOn (uncurry F) (Ioo (-ε) ε ×ˢ U) ∧
        ∀ y ∈ U, F 0 y = y ∧ ∀ t ∈ Ioo (-ε) ε, S.atTime (fun u => F u y) t) :
    ∃ Φ : Flow ℝ M, ∀ x t, S.atTime (fun u => Φ u x) t := by
  choose f hzero hsol using S.exists_global_of_exhaustion ρ hK hρ
  let F (t : ℝ) (x : M) := f x t
  have hadd (t s : ℝ) (x : M) : F (t + s) x = F t (F s x) :=
    congrFun (S.global_unique (show f x (0 + s) = f (f x s) 0 from by
      rw [zero_add, hzero]) (shift _ (hsol x) s) (hsol (f x s))) t
  have hlocal (x : M) : ∃ ε > (0 : ℝ), ∃ U, IsOpen U ∧ x ∈ U ∧
      ContinuousOn (uncurry F) (Ioo (-ε) ε ×ˢ U) := by
    obtain ⟨ε, hε, U, hU, hxU, L, hL, hloc⟩ := local_flow x
    refine ⟨ε, hε, U, hU, hxU, hL.congr (fun z hz => ?_)⟩
    exact S.unique (show 0 ∈ Ioo (-ε) ε from ⟨neg_lt_zero.mpr hε, hε⟩)
      ((hzero z.2).trans (hloc z.2 hz.2).1.symm) (fun _ _ => hsol z.2 _)
      (hloc z.2 hz.2).2 hz.1
  exact ⟨⟨F, continuous_action F hzero hadd hlocal, hadd, hzero⟩, hsol⟩

end PseudoRiemannian.Penrose.LocalSolution
