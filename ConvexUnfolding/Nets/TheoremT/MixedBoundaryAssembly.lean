module
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryFlags
public import ConvexUnfolding.Nets.TheoremT.ExteriorCrossCertificate
public import ConvexUnfolding.Nets.Obstruction.StrictRows

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The protecting port and the tested exterior face lie in different assemblies
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.Strong
open ConvexUnfolding.SectionI.CanB ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.Development.AssemblyGraph ConvexUnfolding.SectionK.AssemblyFaces

theorem port_closed_apart (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β) (X Lay : SectionJ.Fib.RLayout)
    (V : SectionJ.Fib.RField) (C Γ : Rat)
    (hD : SectionJ.Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (hC : C<sideGap x) (hΓ : Γ<rowGap x) (hx1 : Ext.x1 coeffHeight x e=true)
    (k g : Nat) (hk : k=0 ∨ k=1 ∨ k=4) (hg : g<1797) (flag : decide (k=4)≠inBOf (srcN x) e g) :
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    ∀ p, Closed (X (exteriorTreeFace x M (bridgeFace (capPort k)))) p →
      Closed (X (exteriorTreeFace x M g)) p → False := by
  intro M
  let N := srcN x
  let b := bridgeFace (capPort k)
  have hc := (cap_codes N k hk).1
  have hb : b<1797 := Nat.lt_trans (port_faces_upper (capPort k) hc) (by decide)
  have bflag := port_flag N (Val.srcN_pos x src hfwd.1) e hfwd.2.1 b (capPort k) hb hc .refl
  have same : decide (capPort k=0)=decide (k=4) := by rcases hk with rfl|rfl|rfl <;> decide
  rw [same] at bflag
  have flags : inBOf N e b≠inBOf N e g := by rw [bflag]; exact flag
  have certificates := ExteriorSAT.forward_exterior_certificate x src e σ β hfwd X Lay V C Γ hD hx1 b g hb hg flags
  have hr := Labels.forward_route x src hfwd.1 e σ β hfwd.2.1 hfwd.2.2.1 hfwd.2.2.2.1 hfwd.2.2.2.2
  have i := exterior_tree_lt x src hfwd.1 M hr b hb
  have j := exterior_tree_lt x src hfwd.1 M hr g hg
  obtain ⟨_,_,_,hT,hccw,hAU,_⟩ := hD.to_data
  rcases certificates with h|h
  · exact StrictRows.certAny_closedDisjoint _ X Lay V _ C Γ hT _ _ i j hAU _ _ hC hΓ
      (hccw _ i).1 (hccw _ i).2 h
  · exact fun p hp hq => StrictRows.certAny_closedDisjoint _ X Lay V _ C Γ hT _ _ j i hAU _ _ hC hΓ
      (hccw _ j).1 (hccw _ j).2 h p hq hp

#print axioms port_closed_apart
end ConvexUnfolding.SectionK.MixedFaces
