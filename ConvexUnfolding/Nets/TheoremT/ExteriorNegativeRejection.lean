module

public import ConvexUnfolding.Nets.TheoremT.ExteriorNegativeRows
public import ConvexUnfolding.Nets.TheoremT.ExteriorContactFrames

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# First-order rejection of a decoded point or edge with negative contact rows
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskPermutation
open ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts ConvexUnfolding.SectionK.ExteriorOverlap
open ConvexUnfolding.SectionK.ExteriorGrid

noncomputable section

set_option maxRecDepth 6000 in
theorem forward_negative_rejection (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (X Lay : SectionJ.Fib.RLayout) (V : SectionJ.Fib.RField) (C Γ : Rat)
    (hD : SectionJ.Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (hel : Eligible (refP o) (srcN x) e)
    (f g : Nat) (hf : f<1797) (hg : g<1797) (ha : inBOf (srcN x) e f=false) (hb : inBOf (srcN x) e g=true)
    (hneg : let cl := classifyPair (layoutTri (refP o) (srcN x) e f) (layoutTri (refP o) (srcN x) e g)
      let a := rowValue (refP o) (refH o) nuC circumC (srcN x) e f g
      (∃R, cl=.point R ∧ ∀w∈R, a w<0) ∨ (∃R, cl=.edge R ∧ ∃w∈R, a w<0)) :
    let m := FwdC.fwd (Labels.mesh x) x e σ β
    ∃ i j, i<CT.trF (Labels.mesh x) m ∧ j<CT.trF (Labels.mesh x) m ∧ i≠j ∧
      Rejection Lay V i j (sideGap x) (rowGap x) := by
  let m := FwdC.fwd (Labels.mesh x) x e σ β
  let fi := exteriorTreeFace x m
  let N := srcN x
  let P := refP o
  let q := nominalLayout P N e
  obtain ⟨s,t,ord,p,hs,hG,hpl,hp,hq,hrows⟩ := forward_negative_corner x src e σ β hfwd Lay V hD.2 o href hel f g hf hg ha hb hneg
  obtain ⟨hx,hd,hσl,hσt,hβ⟩ := hfwd
  have hr := Labels.forward_route x src hx e σ β hd hσl hσt hβ
  have hP := actual_footprint coeffHeight x src hx o href
  have hi (a : Nat) (ha : a<1797) : fi a<CT.trF (Labels.mesh x) m := exterior_tree_lt x src hx m hr a ha
  obtain ⟨_,_,_,_,hccw,_,_⟩ := hD.1
  let loc := fun a => rowCorner ((corners3 (q a)).idxOf p)
  let idx := fun a => (ord a).index (loc a)
  have placed (a : Nat) (ha : a<1797) (k : Fin 3) :
      corner (Lay (fi a)) ((ord a).index k)=normalize s t (corner (q a) k) := by
    rw [nominal_corner_table]; exact hpl a ha k
  have pe (a : Nat) (ha : a<1797) (hm : p∈corners3 (q a)) :
      carry (Lay (fi a)) (unitAt (idx a))=normalize s t p := by
    rw [unitAt_carry]
    exact (placed a ha _).trans (congrArg _ (located_index (q a) p hm))
  have hne : f≠g := by intro he; rw [he,hb] at ha; contradiction
  refine ⟨fi f,fi g,hi f hf,hi g hg,fun eq => hne (exterior_tree_injective x src hx m hr f g hf hg eq),?_⟩
  let S := fun p => ∃ z, Grid latticeDen z ∧ normalize s t z=p
  have grid (a : Nat) (ha : a<1797) (w : Wt) (hw : w∈U3) : S (carry (Lay (fi a)) w) :=
    placed_unit_lattice _ _ _ hP _ _ _ _ _ hpl a ha w hw
  apply all_tight_rejection Lay V (fi f) (fi g) _ _ (hccw _ (hi _ hf)).2 (hccw _ (hi _ hg)).2 S
    (image_side_reserve _ _ (lattice_side_reserve x) s t hs hG) (grid _ hf) (grid _ hg)
    (unitAt (idx f)) (unitAt (idx g)) (unitAt_mem _) (unitAt_mem _) ((pe g hg hq).trans (pe f hf hp).symm)
  rw [unitAt_field,unitAt_field]
  exact transport_tight_rows s t (q f) (q g) _ _ hs hG (ord f) (ord g)
    (placed _ hf) (placed _ hg) p ⟨hp,hq⟩ _ _ hrows

#print axioms forward_negative_rejection
end
end ConvexUnfolding.SectionK.ExteriorSAT
