module
public import ConvexUnfolding.Nets.Tables.ReliefPacketRoots
public import ConvexUnfolding.Nets.Tables.ReliefPacketMotion

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A zero-strain field vanishing on every nominal bridge

Decoded component coverage extends the zero field over all 1,797 faces.
The nominal fields used in the polarization are glued along the same
selected hinges for every height input.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

set_option maxRecDepth 12000

theorem nominal_glued (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (hN : 0<N) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (nu : Rat) (O : Q2) :
    SelectedCornerGlued P N e (nominalCorners P H nu O N e) := by
  intro h hm a b he hv
  have hh := fieldOf_hinge P H nu O N e hP hd h hm
    (fieldWith_isSome _ _ _ _ _ (decoded_selector_coverage P H N hN e hd h.1
      (selectedHinges_faces N e _ h hm).1))
  change valueOf P H nu O N e h.2.1 b.val=valueOf P H nu O N e h.1 a.val
  simp only [valueOf,triList_getD_corner _ _ a.isLt,triList_getD_corner _ _ b.isLt,←he]
  rcases hv with h0|h1
  · rw [h0]; exact hh.1
  · rw [h1]; exact hh.2

theorem zero_on_decoded_forest (P : Nat → Q2) (N : Nat) (hN : 0<N) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (V : Nat → Fin 3 → Q2)
    (hs : ∀ q, q<1797 → ∀ a b : Fin 3,
      dot (sub (corner (nominalLayout P N e q) b) (corner (nominalLayout P N e q) a))
        (sub (V q b) (V q a))=0)
    (hg : SelectedCornerGlued P N e V) (hr : ∀ c, c<3 → ∀ k, V (bridgeFace c) k=(0,0))
    (q : Nat) (hq : q<1797) : ∀ k, V q k=(0,0) := by
  obtain ⟨c,hc,hpath⟩ := decoded_model_reach P N hN e hd q hq
  clear hq
  induction hpath with
  | refl => exact hr c hc
  | @step f g _ hadj ih =>
    obtain ⟨h,hm,orient⟩ := hadj
    obtain ⟨⟨a,b,ha,hb,hab,ha',hb'⟩,⟨d,k,hd1,hk,hdk,hd',hk'⟩⟩ := hinge_corners P N e hd h hm
    have h1 := hg h hm ⟨a,ha⟩ ⟨d,hd1⟩ (ha'.trans hd'.symm) (Or.inl ha')
    have h2 := hg h hm ⟨b,hb⟩ ⟨k,hk⟩ (hb'.trans hk'.symm) (Or.inr hb')
    have hbnd := selectedHinges_faces N e _ h hm
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact rigid_zero_at_edge _ (model_layout_nondegenerate P N e hP hd _ hbnd.2) _
        (hs _ hbnd.2) _ _ (fun e => hdk (congrArg Fin.val e)) (h1.trans (ih _)) (h2.trans (ih _))
    · exact rigid_zero_at_edge _ (model_layout_nondegenerate P N e hP hd _ hbnd.1) _
        (hs _ hbnd.1) _ _ (fun e => hab (congrArg Fin.val e)) (h1.symm.trans (ih _)) (h2.symm.trans (ih _))

#print axioms nominal_glued
#print axioms zero_on_decoded_forest
end ConvexUnfolding.SectionK.ReliefPackets
