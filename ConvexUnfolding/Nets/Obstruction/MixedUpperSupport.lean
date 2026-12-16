module
public import ConvexUnfolding.Nets.Obstruction.MixedUpperRootHinges
public import ConvexUnfolding.Nets.TheoremT.MixedUpperReference
public import ConvexUnfolding.Nets.TheoremT.MixedRootReferenceGrid
public import ConvexUnfolding.Nets.TheoremT.MixedAxisAlgebra

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The four actual upper placements have their nonport corners strictly on
the far side of the upper source hinge. Every zero case is a compulsory
retained endpoint in the developed disk.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.MaskPermutation ConvexUnfolding.SectionC.SourcePlacement ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionK.SourceSpokes ConvexUnfolding.SectionK.ExteriorGrid ConvexUnfolding.SectionK.SourcePairs
noncomputable section

def UpperFaces (r g : Nat) : Prop := (r=0 ∧ (g=137 ∨ g=286)) ∨ (r=1 ∧ (g=143 ∨ g=281))

private def upperA (r : Nat) : Point Rat := if r=0 then (1/2,rootY) else (1,0)
private def upperB (r : Nat) : Point Rat := if r=0 then (0,0) else (1/2,rootY)

private theorem base_ends (S : Triangle Rat) :
    orient S.a S.b S.a≤0 ∧ orient S.a S.b S.b≤0 := by unfold orient; constructor <;> grind only

theorem actual_upper_support {x e σ β X C Γ} (src : BinarySource.Source) (hf : SectionJ.Fib.DecodedForward x src e σ β)
    (v : RootView x e (FwdC.fwd (Labels.mesh x) x e σ β) X C Γ) (hC : C<sideGap x)
    (r g : Nat) (hg : UpperFaces r g) (k : Fin 3) :
    orient (corner (v.Y r) 0) (corner (v.Y r) 1) (corner (v.Y (g+(2*srcN x+1))) k)≤0 := by
  let N := srcN x
  let ex := g+(2*N+1)
  let R := referenceFace (refP v.o) N e
  have upper : g<561 := by rcases hg with ⟨_,h|h⟩|⟨_,h|h⟩ <;> omega
  have hr : r<2 := by rcases hg with ⟨h,_⟩|⟨h,_⟩ <;> omega
  have hn := Val.srcN_pos x src hf.1
  have rr : r≤2*N := by omega
  have rb : r<nFaces N := by unfold nFaces; omega
  have xb : ex<nFaces N := by dsimp [ex,nFaces]; omega
  obtain ⟨h0,h1,h2⟩ := SourceFlat.reference_roots coeffHeight x src hf.1 v.o v.reference
  have top : (corner (R r) 0,corner (R r) 1)=(upperA r,upperB r) := by
    change ((R r).a,(R r).b)=_
    simp only [R,referenceFace,if_pos rr]
    rcases upper_face_corners N hn (refP v.o) r hr with ⟨rfl,pa,pb,_⟩|⟨rfl,pa,pb,_⟩ <;>
      rw [pa,pb] <;> simp only [h0,h1,h2,upperA,upperB] <;> rfl
  have ff := actual_footprint coeffHeight x src hf.1 v.o v.reference
  obtain ⟨m,hm,_,pts⟩ := ExteriorAtlas.table_corner_placement _ _ e ff hf.2.1 g (by omega)
  have bot : corner (R ex) k=point (extPt 6 (at3 (tabLabels g) k.val)) 0 0 := by
    simp only [R,referenceFace,if_neg (show ¬ex≤2*N by dsimp [ex]; omega),show ex-(2*N+1)=g by dsimp [ex]; omega,
      nominal_corner_table,exterior_points,show tabLabels g=F0 g from lkF g,←(hm.mpr upper)]
    exact (pts k).2
  have pay (h : orient (upperA r) (upperB r) (point (extPt 6 (at3 (tabLabels g) k.val)) 0 0)<0) :
      orient (corner (v.Y r) 0) (corner (v.Y r) 1) (corner (v.Y ex) k)≤0 := by
    have neg {y : Rat} (h : y<0) : 0<(-1)*y := by grind only
    have pos : 0<(-1)*orient (corner (R r) 0) (corner (R r) 1) (corner (R ex) k) := by
      have l : corner (R r) 0=upperA r := congrArg Prod.fst top
      have u : corner (R r) 1=upperB r := congrArg Prod.snd top
      rw [l,u,bot]; exact neg h
    have test := v.positive hC r ex rb xb 0 1 k (-1) (Or.inr rfl) (v.paid src hf.1 r ex rb xb 0 1 k (-1) (Or.inr rfl) pos)
    exact (by grind only : ∀ y : Rat, 0<(-1)*y → y≤0) _ test
  have caps := upper_baseline_roots src hf v
  let M := FwdC.fwd (Labels.mesh x) x e σ β
  have port := body_port_endpoints x src e σ β hf v.Bod v.ordS v.ordE v.body v.sorder v.eorder
  have bind (d u w : Nat) (hd : d<3) (hU : portFace N d=u) (hW : bridgeFace d=w) (hu : u≤2*N) :
      corner (v.Y (w+(2*N+1))) 0=corner (v.Y u) 0 ∧ corner (v.Y (w+(2*N+1))) 2=corner (v.Y u) 1 := by
    have z := port d hd
    change corner (v.Bod (Labels.faceInTree x M (portFace N d))) _=_ ∧ _ at z
    rw [hU,hW] at z
    simp only [RootView.Y,literal_body_corner,rawOrder,show srcN x=N from rfl,
      if_neg (show ¬w+(2*N+1)≤2*N by omega),if_pos hu,Nat.add_sub_cancel]
    exact ⟨congrArg (inversePoint v.s v.t) z.1.symm,congrArg (inversePoint v.s v.t) z.2.symm⟩
  have left := bind 2 0 286 (by decide) rfl (by decide +kernel) (by omega)
  have right := bind 1 1 281 (by decide) rfl (by decide +kernel) (by omega)
  rcases hg with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;> rcases CP.fin3 k with rfl|rfl|rfl <;>
    first | rw [caps.1]; exact (base_ends _).2 | rw [caps.2]; exact (base_ends _).1
          | rw [left.1]; exact (base_ends _).1 | rw [left.2]; exact (base_ends _).2
          | rw [right.1]; exact (base_ends _).1 | rw [right.2]; exact (base_ends _).2
          | apply pay; decide +kernel

#print axioms actual_upper_support
end
end ConvexUnfolding.SectionK.MixedFaces
