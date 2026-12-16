module

public import ConvexUnfolding.Nets.Unfoldings.SourceCutEdges
public import ConvexUnfolding.Nets.Canonical.ConBody
public import ConvexUnfolding.Nets.Fibers.H2FromRoots

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Rejection of a bad block from an actual accepted checker development

Only the source patch-tree consequence of the inverse decoder is used in
the geometry. The final corollary obtains that consequence from the
existing decoded-exterior specification.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development.SourceCut
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskAdapter
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
  ConvexUnfolding.SectionI.Fib.Hol ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
  ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.SourcePlacement
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionG.SourcePatchCuts
  ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.DoubletClassification
  ConvexUnfolding.SectionG.AllMaskCount ConvexUnfolding.CountingSimplePadding

noncomputable section

/-- Every bad block in an accepted source tree gives the inherited overlap witness. -/
theorem cut_data_of_bad_block (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hc : check (Labels.mesh x) mask=true) (ss : W) (hnss : srcN x=3*ss.length)
    (h3 : ThreeRootCut (srcN x) (BE.SW (srcN x) mask))
    (ho : IsOwnerWord (srcN x) (BE.SW (srcN x) mask) (CountingPadding.owners (liftBits ss)))
    (t : Nat) (ht : t<ss.length)
    (hb : (((BE.SW (srcN x) mask).drop (9*t)).take 9)=badBlock (ss.getD t false)) :
    CT.CutDataT (Labels.mesh x) mask := by
  let N := srcN x
  let T := srcT x
  let H := Ext.coeffHeight
  let L := compressionBits (H x)
  let s := ss.getD t false
  let k := BE.kOf s t
  let r := BE.rOf s
  let rest : Nat → Nat → Nat := fun _ _ => 0
  let gi := Labels.faceInTree x mask
  let lf := fun a b => gi (DS.lfP N rest a b)
  have hk : k+2≤N := by
    change BE.kOf s t+2≤srcN x
    rw [hnss]
    cases s <;> simp [BE.kOf] <;> omega
  have hr01 : r=0 ∨ r=1 := by cases he : s <;> simp [r,he,BE.rOf]
  have hr := (RT.valid_of_check _ _ hc).2
  have hpatch := (source_patch_duality N _ h3.1).mpr h3
  obtain ⟨o,href,_⟩ := Con.construct_spec x src hx L (1/power (reliefExponent (H x)))
  have href' : Con.reference H x=some o := href
  obtain ⟨Bod,Lay,U,ord,_,_,hB,_,hF,hT,_,_,_,_,_,hord,hflat,hccw,hs⟩ :=
    source_frame_full_data x src hx o href' mask hr hpatch
  let R := 16*power (bitLength (1799+2*N))
  let C := CT.C5 H x o 4 R ((Labels.recordInput x mask).length-1)
  let p := schedP H x o
  let g := gammaExponent p
  let P := Ext.refP o
  let u := treeVertexField x mask U
  have cut := actual_cutDev x src hx mask hr o href' Bod Lay ord U hord hflat hccw hs rest k r hk hr01
  have hk0 : k<N := by omega
  have hk1 : k+1<N := by omega
  have hkappa := actual_tree_source_hkappa x src hx mask hr o href' ord U hord hs rest (k+1) hk1
  rw [show 285+(k+1)=285+k+1 by omega] at hkappa
  obtain ⟨_,_,hN,hTar,hn,hTarget,_,_⟩ := reference_source_data H x src hx o href'
  have hn0 : 0<N := by change 0<srcN x; omega
  have ht0 : 0<T := by change 0<srcT x; omega
  have sourcePoint (i : Nat) (hi : i<N) : P (285+i)=(1/2,literalSourceY N T L i) := by
    have hi' : i<o.compiled.weights.length := by rw [hN]; exact hi
    simpa only [hN,hTar] using SPos.refP_source H x src hx o href' i hi'
  obtain ⟨hr0,hr1,_⟩ := SourceFlat.reference_roots H x src hx o href'
  have hrp : ∃ rx : Rat, P r=(rx,0) ∧ -1≤rx-1/2 ∧ rx-1/2≤1 := by
    rcases hr01 with h|h
    · rw [h]; exact ⟨0,hr0,by decide +kernel,by decide +kernel⟩
    · rw [h]; exact ⟨1,hr1,by decide +kernel,by decide +kernel⟩
  obtain ⟨rx,hrp,hrx⟩ := hrp
  have hg : 865+L≤g := by
    have hline := (HSchedule.gamma_lines p (show p.marginLossBits=2 from rfl)).2.1
    change 864+L<g at hline
    omega
  have hret := BE.badBlock_retained_owner ss mask (hnss ▸ h3) (hnss ▸ ho) t ht (hnss ▸ hb)
  rw [←hnss] at hret
  have hglue : ∀ z∈[285+k,285+k+1], ∀ w∈DS.nbS N z, w∉[285+k,285+k+1] →
      ¬(z=285+k ∧ w=r) → u (lf z w) z=u (lf w z) z ∧ u (lf z w) w=u (lf w z) w := by
    intro z hz w hw hout hzw
    have hz' : 285≤z ∧ z<285+N := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      omega
    exact star_tree_glued x src hx mask hc U hF.1 rest z w hz' hw (hret z hz w hw hout hzw)
  have hsym := DS.sym_src N k hk1
  have hcompU := star_tree_compat x src hx mask hr o href' ord U hord hs rest k hk0 _ hsym.1
  have hcompL := star_tree_compat x src hx mask hr o href' ord U hord hs rest (k+1) hk1 (285+k)
    (by simpa only [show 285+(k+1)=285+k+1 by omega] using hsym.2)
  rw [show 285+(k+1)=285+k+1 by omega] at hcompL
  have hcore := CB.cutCore_badBlock (Labels.mesh x) mask Bod Lay U 4 C N T L g hn0 ht0
    hg k r hk hr01 P u rest gi (1/2) rx (sourcePoint k hk0)
    (by simpa only [show 285+(k+1)=285+k+1 by omega] using sourcePoint (k+1) hk1)
    hrp hrx hglue hcompU hcompL hkappa cut
  exact ⟨Bod,Lay,U,4,C,CT.G H x o,⟨hB,hT⟩,hcore⟩

/-- H2(b) uses only the accepted source-tree consequence of the inverse decoder. -/
theorem h2b_of_source_cuts
    (cuts : ∀ x src, BinarySource.parse x=some src → ∀ m : W,
      m.length=(Labels.mesh x).edges.length → check (Labels.mesh x) m=true →
      srcOf src (layoutOf x) m=BE.SW (srcN x) m ∧ ThreeRootCut (srcN x) (BE.SW (srcN x) m)) :
    H2bSpec Labels.mesh := by
  apply CT.h2b_of_cutDataT
  intro x src hx mask hm hc ss hss ho t ht hb
  obtain ⟨hs,h3⟩ := cuts x src hx mask hm hc
  rw [hs,←srcN_of_parse hx] at ho
  rw [hs] at hb
  apply cut_data_of_bad_block x src hx mask hc ss _ h3 ho t _ hb
  · rw [hss,srcN_of_parse hx]
  · rw [hss]; exact ht

theorem h2b_of_decoded (hdec : DecodedSpec Labels.mesh) : H2bSpec Labels.mesh := by
  apply h2b_of_source_cuts
  intro x src hx mask hm hc
  obtain ⟨hs,h3,_⟩ := HR.combinatorics_of_check Labels.mesh (CanB.geoCon Ext.coeffHeight) (CanB.check_spec_con Ext.coeffHeight Labels.body_valid)
    hdec x src hx mask hm hc
  exact ⟨hs,h3⟩

#print axioms h2b_of_source_cuts
#print axioms cut_data_of_bad_block
#print axioms h2b_of_decoded
end
end ConvexUnfolding.SectionJ.Development.SourceCut
