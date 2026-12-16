module
public import ConvexUnfolding.Nets.TheoremT.ExteriorRootAxisCases
public import ConvexUnfolding.Nets.Unfoldings.ExteriorAssemblyAnchors
public import ConvexUnfolding.Nets.TheoremT.ExteriorPairDecisions
public import ConvexUnfolding.Nets.TheoremT.ExteriorActualRows

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The remaining horizontal source case lies on the source-one sector
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorRootRows
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
open ConvexUnfolding.SectionK.ExteriorX1 ConvexUnfolding.SectionK.AssemblyFaces

set_option maxRecDepth 8000 in
theorem source_horizontal_constant_or_sector (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (ho : Con.preliminary x=some o) (e : W) (hd : decode (srcN x) e=true)
    (f g : Nat) (r : Row) (hf : f<561) (hg : g<561) (hr : IsRow (refP o) (srcN x) e f g r)
    (hy : r.2.2.2=0) (z : Nat) (hz : z<2) (ha : r.1<3)
    (hp : tableCorner (refP o) (srcN x) e f ⟨r.1,ha⟩=fpPt z) :
    (compileRow (refP o) (refH o) nuC circumC (srcN x) e f g r).constant≠0 ∨
      (z=1 ∧ f=281 ∧ 141≤g ∧ g<281 ∧ inBOf (srcN x) e g=true) := by
  have hP := footprintVtab x src hx o ho
  have hN := Val.srcN_pos x src hx
  obtain ⟨dx,hfc⟩ := horizontal_source_cases _ _ e hP hd f g r hf hg hr hy z hz ⟨r.1,ha⟩ hp rfl
  obtain ⟨_,_,_,hb,eq,_⟩ := isRow_geometry _ _ _ hP f g r hr
  have hq : tableCorner (refP o) (srcN x) e g ⟨r.2.1,hb⟩=fpPt z := by
    rw [←nominal_corner_table,located_corner,←eq,←located_corner _ _ _ _ ⟨r.1,ha⟩,nominal_corner_table]
    exact hp
  have cf := bridge_pair_constant _ _ _ hN e hP hd (root_base_height x src hx o ho) f g r ha hb dx hy z hz hp hq
  by_cases hz0 : z=0
  · apply Or.inl; apply cf; simpa only [hz0,ite_true] using hfc
  · have hz1 : z=1 := by omega
    rw [if_neg hz0] at hfc
    obtain ⟨c,hc,ef,eg,_⟩ := hr
    obtain ⟨_,_,_,gb,_⟩ := contact_membership _ _ _ c hc
    rw [eg] at gb
    have hroot := port_flag (srcN x) hN e hd (bridgeFace 1) 1
      (Nat.lt_trans (port_faces_upper 1 (by decide)) (by decide)) (by decide) .refl
    rw [bridge_numbers.2.1] at hroot
    rcases hfc with ⟨_,h⟩|⟨h,hm⟩
    · have eh : false=true := hroot.symm.trans (h ▸ gb)
      exact False.elim (Bool.false_ne_true eh)
    · by_cases hg0 : g=140
      · apply Or.inl; apply cf; rw [if_neg hz0]; exact Or.inr ⟨h,hg0⟩
      · simp only [belowOne,List.mem_cons,List.not_mem_nil,or_false] at hm
        exact Or.inr ⟨hz1,h,by omega,by omega,gb⟩

#print axioms source_horizontal_constant_or_sector
end ConvexUnfolding.SectionK.ExteriorRootRows
