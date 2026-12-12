import PseudoRiemannian.Matter.EnergyConditions.ClassicalNormalVariation
import PseudoRiemannian.Matter.EnergyConditions.ClassicalScaledSpray

/-!
# Affine geodesics with prescribed endpoints

At a fixed small positive time, invert the map recording the initial
position and mean velocity. Composing the inverse with the scaled
displacement gives initial data smooth in both endpoints. The local
left inverse guarantees that coinciding endpoints give zero velocity.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology

local notation "V" => (Fin 4 → ℝ)
local notation "W" => (V × V)

variable {g : MetricField 4} {x : V} {F : ℝ × W → W}

private theorem endpoint_inverse {s : ℝ} (hs : 0 < s)
    (hF : ContDiffAt ℝ 2 F (s,x,0))
    (hstat : ∀ᶠ y in 𝓝 x, F (s,y,0) = (y,0))
    (L : W ≃L[ℝ] W)
    (hd : HasFDerivAt (fun z : W => (z.1,s⁻¹ • ((F (s,z)).1 - z.1)))
      (L : W →L[ℝ] W) (x,0)) :
    ∃ A : W → W, ContDiffAt ℝ 2 A (x,x) ∧ A (x,x) = (x,0) ∧
      (∀ᶠ z in 𝓝 (x,x), (A z).1 = z.1 ∧ (F (s,A z)).1 = z.2) ∧
      ∀ᶠ y in 𝓝 x, A (y,y) = (y,0) := by
  let G : W → W := fun z => (z.1,s⁻¹ • ((F (s,z)).1 - z.1))
  let J : W → W := fun z => (z.1,s⁻¹ • (z.2 - z.1))
  have hG : ContDiffAt ℝ 2 G (x,0) := by
    have hf := hF.comp (x,(0 : V)) (f := fun z => (s,z)) (by fun_prop)
    exact contDiffAt_fst.prodMk ((contDiffAt_const (c := s⁻¹)).smul (hf.fst.sub contDiffAt_fst))
  have hJ : ContDiffAt ℝ 2 J (x,x) := by unfold J; fun_prop
  have hbase : J (x,x) = G (x,0) := by simp [J, G, hstat.self_of_nhds]
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by decide
  let H := hG.localInverse hd hn
  have hH : ContDiffAt ℝ 2 H (J (x,x)) := by
    rw [hbase]
    exact hG.to_localInverse hd hn
  have hleft : ∀ᶠ z in 𝓝 (x,(0 : V)), H (G z) = z :=
    (hG.hasStrictFDerivAt hd hn).eventually_left_inverse
  have hright : ∀ᶠ z in 𝓝 (J (x,x)), G (H z) = z := by
    rw [hbase]
    exact (hG.hasStrictFDerivAt hd hn).eventually_right_inverse
  refine ⟨H ∘ J, hH.comp _ hJ, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, hbase]
    exact hleft.self_of_nhds
  · filter_upwards [hJ.continuousAt.eventually hright] with z hz
    have h₁ := congrArg Prod.fst hz
    change (H (J z)).1 = z.1 at h₁
    have h₂ : s⁻¹ • ((F (s,H (J z))).1 - (H (J z)).1) = s⁻¹ • (z.2 - z.1) :=
      congrArg Prod.snd hz
    rw [h₁] at h₂
    refine ⟨h₁, ?_⟩
    have h := congrArg (fun v : V => s • v) h₂
    simpa only [Function.comp_apply, smul_inv_smul₀ hs.ne', sub_left_inj] using h
  · have ht : ContinuousAt (fun y : V => (y,(0 : V))) x := by fun_prop
    filter_upwards [ht.eventually hleft, hstat] with y hy hfy
    have he : J (y,y) = G (y,0) := by simp [J, G, hfy]
    rw [Function.comp_apply, he]
    exact hy

/-- A single time scale works for all nearby initial states and the whole
closed parameter interval. -/
private theorem eventually_rescale {P : ℝ × W → Prop} {z : W}
    (h : ∀ᶠ w in 𝓝 ((0 : ℝ),z), P w) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᶠ u in 𝓝 z, ∀ r ∈ Icc (0 : ℝ) 1, P (s*r,u) := by
  obtain ⟨T,hT,U,hU,hsub⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,hI⟩ := (nhds_basis_Ioo (0 : ℝ)).mem_iff.mp hT
  filter_upwards [Ioo_mem_nhdsGT hb] with s hs
  filter_upwards [hU] with u hu r hr
  have hsr : s*r ∈ Ioo a b :=
    ⟨ha.trans_le (mul_nonneg hs.1.le hr.1), (mul_le_of_le_one_right hs.1.le hr.2).trans_lt hs.2⟩
  exact hsub (show (s*r,u) ∈ T ×ˢ U from ⟨hI hsr, hu⟩)

private def SprayPoint (g : MetricField 4) (F : ℝ × W → W) (w : ℝ × W) : Prop :=
  ContDiffAt ℝ 2 F w ∧ (F w).1 ∈ g.domain ∧ F (w.1,w.2.1,0) = (w.2.1,0) ∧
    ∀ᶠ t in 𝓝 w.1, HasDerivAt (fun u => F (u,w.2)) (chartSpray g (F (t,w.2))) t

private theorem variation_of_endpoint_inverse {s : ℝ} {A : W → W}
    (hpoint : ∀ᶠ z in 𝓝 (x,(0 : V)), ∀ r ∈ Icc (0 : ℝ) 1, SprayPoint g F (s*r,z))
    (h0 : ∀ᶠ z in 𝓝 (x,(0 : V)), F (0,z) = z)
    (hA : ContDiffAt ℝ 2 A (x,x)) (ha : A (x,x) = (x,0))
    (he : ∀ᶠ z in 𝓝 (x,x), (A z).1 = z.1 ∧ (F (s,A z)).1 = z.2)
    (hd : ∀ᶠ y in 𝓝 x, A (y,y) = (y,0)) :
    ∃ D : Set V, x ∈ D ∧ Nonempty (NormalVariation g D) := by
  have ht : Tendsto A (𝓝 (x,x)) (𝓝 (x,(0 : V))) := ha ▸ hA.continuousAt.tendsto
  have hgood := ((he.and (hA.eventually (by simp))).and (ht.eventually (h0.and hpoint)))
  obtain ⟨U,hU,T,hT,hsub⟩ := mem_nhds_prod_iff.mp hgood
  obtain ⟨D,hD,hopen,hx⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hU hT) hd)
  have good (y : V) (hy : y ∈ D) (z : V) (hz : z ∈ D) :=
    hsub (show (y,z) ∈ U ×ˢ T from ⟨(hD hy).1.1,(hD hz).1.2⟩)
  refine ⟨D,hx,⟨{
    isOpen := hopen
    c := fun y z r => (F (s*r,A (y,z))).1
    regular := ?_
    start := ?_
    stop := ?_
    diagonal := ?_
    geodesic := ?_ }⟩⟩
  · intro y hy z hz r hr
    have h := good y hy z hz
    have hu := h.1.2.comp ((y,z),r) (f := Prod.fst) contDiffAt_fst
    have hv : ContDiffAt ℝ 2 (fun w : W × ℝ => (s*w.2,A w.1)) ((y,z),r) :=
      ((contDiffAt_const (c := s)).mul contDiffAt_snd).prodMk hu
    exact ((h.2.2 r hr).1.comp ((y,z),r) (f := fun w => (s*w.2,A w.1)) hv).fst
  · intro y hy z hz
    have h := good y hy z hz
    rw [mul_zero, h.2.1]
    exact h.1.1.1
  · intro y hy z hz
    rw [mul_one]
    exact (good y hy z hz).1.1.2
  · intro y hy r hr
    have h := ((good y hy y hy).2.2 r hr).2.2.1
    have he : A (y,y) = (y,0) := (hD hy).2
    rw [he] at h ⊢
    exact congrArg Prod.fst h
  · intro y hy z hz r hr
    have h := (good y hy z hz).2.2 r hr
    exact ⟨h.2.1, spray_rescale_geodesic (f := fun t => F (t,A (y,z))) (s := s) h.2.2.2⟩

/-- A C² spray flow near a resting state gives affine geodesics varying
jointly in the two endpoints and their affine parameter. -/
theorem exists_normalVariation_of_flow (hx : x ∈ g.domain)
    (hF : ContDiffAt ℝ 2 F (0,x,0))
    (h0 : ∀ᶠ z in 𝓝 (x,(0 : V)), F (0,z) = z)
    (hstat : ∀ᶠ w in 𝓝 ((0 : ℝ),x), F (w.1,w.2,0) = (w.2,0))
    (hode : ∀ᶠ w in 𝓝 ((0 : ℝ),x,(0 : V)),
      HasDerivAt (fun t => F (t,w.2)) (chartSpray g (F w)) w.1) :
    ∃ D : Set V, x ∈ D ∧ Nonempty (NormalVariation g D) := by
  have hvel : ∀ᶠ z in 𝓝 (x,(0 : V)), HasDerivAt (fun t => (F (t,z)).1) z.2 0 := by
    have ht : ContinuousAt (fun z : W => ((0 : ℝ),z)) (x,0) := by fun_prop
    filter_upwards [h0,ht.eventually hode] with z hz hd
    change HasDerivAt (fun t => F (t,z)) (chartSpray g (F (0,z))) 0 at hd
    rw [hz] at hd
    exact (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt 0 hd
  have hpoint : ∀ᶠ w in 𝓝 ((0 : ℝ),x,(0 : V)), SprayPoint g F w := by
    have hm : (F (0,x,0)).1 ∈ g.domain := by rw [h0.self_of_nhds]; exact hx
    have ht : ContinuousAt (fun w : ℝ × W => (w.1,w.2.1)) (0,x,0) := by fun_prop
    filter_upwards [hF.eventually (by simp), hF.fst.continuousAt (g.isOpen_domain.mem_nhds hm),
      ht.eventually hstat, eventually_eventually_nhds.mpr hode] with w hw hmem hs hd
    have hu : ContinuousAt (fun t : ℝ => (t,w.2)) w.1 := by fun_prop
    exact ⟨hw,hmem,hs,hu.eventually hd⟩
  obtain ⟨s,⟨hs,⟨L,hL⟩⟩,hgood⟩ := (((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    (scaledEndpoint_regular hF h0 hvel)).and (eventually_rescale hpoint)).exists
  have hslice : ∀ᶠ z in 𝓝 (x,(0 : V)), SprayPoint g F (s,z) := by
    filter_upwards [hgood] with z hz
    simpa only [mul_one] using hz 1 (right_mem_Icc.mpr zero_le_one)
  have hrest : ∀ᶠ y in 𝓝 x, F (s,y,0) = (y,0) := by
    have ht : ContinuousAt (fun y : V => (y,(0 : V))) x := by fun_prop
    filter_upwards [ht.eventually hslice] with y hy using hy.2.2.1
  obtain ⟨A,hA,ha,he,hd⟩ := endpoint_inverse hs hslice.self_of_nhds.1 hrest L hL
  exact variation_of_endpoint_inverse hgood h0 hA ha he hd

end PseudoRiemannian.Penrose.SpacetimeAtlas
