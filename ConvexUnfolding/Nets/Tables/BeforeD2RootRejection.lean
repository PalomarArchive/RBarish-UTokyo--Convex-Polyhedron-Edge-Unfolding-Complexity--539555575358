module

public import ConvexUnfolding.Nets.Tables.BeforeD2RootCuts
public import ConvexUnfolding.Nets.Fibers.CutTree
public import ConvexUnfolding.Nets.Fibers.FiberReduction
public import ConvexUnfolding.Nets.Heights.WordPrograms
public import ConvexUnfolding.Nets.Tables.BeforeD2RootActiveLoads

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Owner-load rejection using the partial decoder

For an accepted mask, the partial exterior forest and the full retained tree
give a source patch tree and hence a three-root cut. Combining this cut with
a tree-indexed root witness gives the rejection required by H2(a).
The witness supplies the two checker face indices, their corner permutations
and the strict side estimates. The two active baseline rows then follow
from the owner-load bounds and exclusion of the missing-baseline case.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.CT
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.SourcePatchCuts
open ConvexUnfolding.SectionG.DoubletClassification
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionI.Fib.L43 ConvexUnfolding.SectionI.Fib.MC
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.CountingSimplePadding Complexity

/-- Use the partial exterior forest to recover the actual source cut. -/
theorem beforeD2_source_cut (mesh : W → MaskAdapter.Mesh) (geo : W → W → Bool)
    (hCheck : CheckSpec mesh geo)
    (x : W) (src : BinarySource.Source) (hp : BinarySource.parse x = some src) (m : W)
    (hm : m.length = (mesh x).edges.length) (hc : MaskAdapter.check (mesh x) m = true)
    (hd : DecodeBeforeD2 (srcN x) (extPart 2697 (ExteriorMesh.extPos (srcN x)) m)) :
    srcOf src (layoutOf x) m = srcPart (3*srcN x) (ExteriorMesh.srcPos (srcN x)) m ∧
    PatchTree (srcN x) (srcPart (3*srcN x) (ExteriorMesh.srcPos (srcN x)) m) ∧
    ThreeRootCut (srcN x) (srcPart (3*srcN x) (ExteriorMesh.srcPos (srcN x)) m) := by
  have hN1 : 1≤3*(BinarySource.compileSource src).triples := ExteriorCount.nSrc_pos x src hp
  have en := srcN_of_parse hp
  have hFr : FrameIncidence (3*(BinarySource.compileSource src).triples) (layoutOf x).nQ Kext
      (layoutOf x).extEnds (layoutOf x).port (layoutOf x).portOuter := by
    simp only [layoutOf,ExteriorCount.layout,Kext,en]
    exact ExteriorMesh.frame_incidence _ hN1
  have hDF : DecodedForest (3*(BinarySource.compileSource src).triples) (layoutOf x).nQ Kext
      (layoutOf x).extEnds (layoutOf x).port (layoutOf x).portOuter (extPart Kext (layoutOf x).extPos m) := by
    simp only [layoutOf,ExteriorCount.layout,Kext,en] at hd ⊢
    exact decodedForest_beforeD2 _ hN1 _ hd
  obtain ⟨hft,_⟩ := (hCheck x src hp m hm).mp hc
  have hsl : (srcOf src (layoutOf x) m).length=3*(3*(BinarySource.compileSource src).triples) := by
    simp [srcPart]
  have hpt := (gluing hN1 hFr hDF hsl).mp hft
  have h3 := (source_patch_duality _ _ hsl).mp hpt
  have hs : srcOf src (layoutOf x) m = srcPart (3*srcN x) (ExteriorMesh.srcPos (srcN x)) m := by
    simp only [srcOf, layoutOf, ExteriorCount.layout, en]
  refine ⟨hs, ?_, ?_⟩
  · rw [← hs, en]; exact hpt
  · rw [← hs, en]; exact h3

/-- Reject a tree-indexed root witness using its D1/D4 footprint. -/
theorem beforeD2_root_reject (N : Nat) (o : List Nat) (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (m : MaskAdapter.Mesh) (mask : List Bool)
    (h3 : ThreeRootCut N (srcPart (3*N) (ExteriorMesh.srcPos N) mask))
    (ho : IsOwnerWord N (srcPart (3*N) (ExteriorMesh.srcPos N) mask) o)
    (hd : DecodeBeforeD2 N (extPart 2697 (ExteriorMesh.extPos N) mask))
    (h : RootDataT N mask c m) : MaskAdapter.check m mask = false := by
  obtain ⟨y, hpar, ⟨hfree, hreach, hacyc⟩, X, Lay, V, Bw, C, Γ, hD, μ, Fb, S, pos, u, lf, nb, lam, sL, sR,
    hμ, hF, hΓ, hSn, hSd, hnb, hcyc, hsym, hxy, hglue, hint, hsq, hE, hL, hR, hLR, hpL, hpR, hLa, hLb,
    hRa, hRb, hV0, hV1, hW0, hW1, hl0, hl1, hlμ, hB, hccwL, hccwR, hsL1, hsL2, hsR1, hsR2, hqx, hK⟩ := h
  have hcand := (beforeD2_root_descendants N mask o c y hc h3 ho hd hpar hfree hreach).1
  have hx : c ∈ S := (hSd c).mpr Reach.refl
  have hy : y ∉ S := fun h => hacyc ((hSd y).mp h)
  have hhinge : ∀ z ∈ S, ∀ w ∈ nb z, w ∉ S → ¬(z = c ∧ w = y) →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w := by
    intro z hz w hw hwS hzw
    apply hglue z hz w hw
    intro hKm
    by_cases hyx : z = y ∧ w = c
    · exact hwS (hyx.2 ▸ hx)
    · exact hwS ((hSd w).mpr (Reach.step ((hSd z).mp hz) ⟨hKm, by
        rintro (h | h)
        · exact hzw h
        · exact hyx h⟩))
  exact cut_reject_tree m mask X Lay V Bw C Γ hD μ Fb hμ hF hΓ pos u lf S hSn nb hnb hcyc hsym c y hx hy
    hxy hhinge hint hsq hE hL hR hLR sL sR hpL hpR hLa hLb hRa hRb hV0 hV1 hW0 hW1 lam hl0 hl1 hlμ hB
    hccwL hccwR hsL1 hsL2 hsR1 hsR2 (hqx hcand) hK

end ConvexUnfolding.SectionJ.Registered

namespace ConvexUnfolding.SectionK.RootCutGeometry

open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionG.DoubletClassification
open ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.SectionH.CountingExterior ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered

/-- Forbidden loads phrased directly on the actual mask's source word. -/
def forbiddenMaskRoot (x mask ownerBits : List Bool) (owner : List Nat) (c : Nat) : Prop :=
  let ws := srcWeights x
  let N := srcN x
  let T := srcT x
  ((c=0 ∨ c=1) ∧ ReliefSelection.baselineLoad c*T+1 ≤ SATWeights.choose ws ownerBits) ∨
  ((c=0 ∨ c=1) ∧ ¬MC.Kmask N mask c (L43.baseOf c) ∧ 1≤SATWeights.choose ws ownerBits) ∨
  (c=2 ∧ ∃ i, i<N ∧ owner.getD i 0=2)

theorem h2a_and_decode_of_root_rejections (mesh : W → MaskAdapter.Mesh)
    (geo : W → W → Bool) (hCheck : CheckSpec mesh geo)
    (hPartial : ∀ x src, BinarySource.parse x=some src → ∀ m : W,
      m.length=(mesh x).edges.length → MaskAdapter.check (mesh x) m=true →
      DecodeBeforeD2 (srcN x) (extPart 2697 (extPos (srcN x)) m))
    (reject : ∀ x src, BinarySource.parse x=some src → ∀ m : W,
      m.length=(mesh x).edges.length →
      ∀ o, IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m) o →
      ∀ c, (c=0 ∨ c=1 ∨ c=2) → forbiddenMaskRoot x m (o.map (fun v => v==c)) o c →
      MaskAdapter.check (mesh x) m=false) :
    H2aSpec mesh ∧ Fib.DecodedSpec mesh := by
  have h2a : H2aSpec mesh := by
    apply Asm.h2a_of_rejections mesh
    · intro x src hx m hm o ho load
      exact reject x src hx m hm o ho 0 (by decide) (Or.inl ⟨Or.inl rfl,by
        simpa [ReliefSelection.baselineLoad,srcT_of_parse hx,srcWeights_of_parse hx] using load⟩)
    · intro x src hx m hm o ho load
      exact reject x src hx m hm o ho 1 (by decide) (Or.inl ⟨Or.inr rfl,by
        simpa [ReliefSelection.baselineLoad,srcT_of_parse hx,srcWeights_of_parse hx] using load⟩)
    · intro x src hx m hm o ho i hi he
      exact reject x src hx m hm o ho 2 (by decide)
        (Or.inr (Or.inr ⟨rfl,i,by rwa [srcN_of_parse hx],he⟩))
  refine ⟨h2a,?_⟩
  intro x src hx m hm hck
  have hd := hPartial x src hx m hm hck
  obtain ⟨hSrc,_,h3⟩ := beforeD2_source_cut mesh geo hCheck x src hx m hm hck hd
  obtain ⟨o,ho'⟩ := ownerWord_exists h3
  have ho : IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m) o := by
    rw [hSrc,←srcN_of_parse hx]; exact ho'
  obtain ⟨hl0,hl1,hno2⟩ := h2a x src hx m hm hck o ho
  obtain ⟨hwl,hsum⟩ := compiled_facts hx
  have ht := ReliefSelection.Programs.srcT_pos hx
  rw [srcT_of_parse hx] at ht
  change decode (srcN x) (extPart 2697 (extPos (srcN x)) m)=true
  apply (decode_iff_beforeD2 _ _).mpr
  refine ⟨hd,active_baseline_rows (srcN x) (BinarySource.compileSource src).target m
    (BinarySource.compileSource src).weights o (by rwa [srcN_of_parse hx])
    hsum ht ho'.1 (fun i hi => ⟨(ho'.2 i hi).1,hno2 i (by rwa [←srcN_of_parse hx])⟩) hl0 hl1 ?_⟩
  intro c h01 hn load
  have hf := reject x src hx m hm o ho c (by omega)
    (Or.inr (Or.inl ⟨h01,hn,by simpa only [srcWeights_of_parse hx] using load⟩))
  exact Bool.noConfusion (hck.symm.trans hf)

/-- On an actual checked mask, a tree-indexed witness for each forbidden load
supplies the exclusions used in both the H2(a) and active-baseline tests. -/
theorem h2a_and_decode_of_root_witnesses (mesh : W → MaskAdapter.Mesh)
    (geo : W → W → Bool) (hCheck : CheckSpec mesh geo)
    (hPartial : ∀ x src, BinarySource.parse x=some src → ∀ m : W,
      m.length=(mesh x).edges.length → MaskAdapter.check (mesh x) m=true →
      DecodeBeforeD2 (srcN x) (extPart 2697 (extPos (srcN x)) m))
    (witness : ∀ x src, BinarySource.parse x=some src → ∀ m : W,
      m.length=(mesh x).edges.length → MaskAdapter.check (mesh x) m=true →
      ThreeRootCut (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) m) →
      DecodeBeforeD2 (srcN x) (extPart 2697 (extPos (srcN x)) m) →
      ∀ o, IsOwnerWord (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) m) o →
      ∀ c, (c=0 ∨ c=1 ∨ c=2) → forbiddenMaskRoot x m (o.map (fun v => v==c)) o c →
      CT.RootDataT (srcN x) m c (mesh x)) :
    H2aSpec mesh ∧ Fib.DecodedSpec mesh := by
  apply h2a_and_decode_of_root_rejections mesh geo hCheck hPartial
  intro x src hx m hm o ho c hc hbad
  cases hck : MaskAdapter.check (mesh x) m with
  | false => rfl
  | true =>
    have hd := hPartial x src hx m hm hck
    obtain ⟨hSrc,_,h3⟩ := beforeD2_source_cut mesh geo hCheck x src hx m hm hck hd
    rw [hSrc,←srcN_of_parse hx] at ho
    have wit := witness x src hx m hm hck h3 hd o ho c hc hbad
    exact hck.symm.trans (beforeD2_root_reject (srcN x) o c hc (mesh x) m h3 ho hd wit)

#print axioms h2a_and_decode_of_root_witnesses
#print axioms h2a_and_decode_of_root_rejections
end ConvexUnfolding.SectionK.RootCutGeometry
