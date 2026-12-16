module

public import ConvexUnfolding.Nets.Tables.BeforeD2RootUpperHinges

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The actual upper exterior in the source frame before D2

All paths and retained upper hinges use the actual mask.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

noncomputable section

/-- Every upper triangle has its literal coordinates, up to the one rigid source frame. -/
theorem upper_placement_beforeD2 (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (q : Nat → Triangle Rat)
    (hq : Fib.RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (hpatch : PatchTree (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask))
    (ordS ordE : Nat → Order)
    (hS : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ordS f).index k)=
        SourceFlat.label (srcN x) f k)
    (hE : ExteriorOrderLabels x mask ordE)
    (e : W) (he : extPart 2697 (extPos (srcN x)) mask=e) (hd : DecodeBeforeD2 (srcN x) e) :
    ∀ f, f<561 → permute (ordE f) (q (exteriorTreeFace x mask f))=
      mapTriangle (normalize (SourceFlat.face (srcN x) (refP o) 0)
        (permute (ordS 0) (q (Labels.faceInTree x mask 0))))
        (nominalLayout (refP o) (srcN x) CanB.e0 f) := by
  let s := SourceFlat.face (srcN x) (refP o) 0
  let t := permute (ordS 0) (q (Labels.faceInTree x mask 0))
  let Q := fun f => permute (ordE f) (q (exteriorTreeFace x mask f))
  let P := nominalLayout (refP o) (srcN x) CanB.e0
  let R := fun f => mapTriangle (normalize s t) (P f)
  have hnd : Nondegenerate s := Rat.ne_of_gt
    (SourceFlat.reference_source_positive coeffHeight x src hx o href 0 (by omega))
  have hgram : RootGram s t := rootGram_of_corner_metrics t s
    (source_order_metric x src hx mask hr o q hq ordS hS 0 (by omega))
  have hm : ∀ i j, Adj (selEdges (srcN x) e upperV) i j → ∀ k l : Fin 3,
      sq (sub (corner (Q j) l) (corner (Q j) k))=
        sq (sub (corner (R j) l) (corner (R j) k)) := by
    intro i j h k l
    obtain ⟨z,_,_,_,hf,hg,hij⟩ := upper_selected_witness _ _ i j h
    have hj : j<1797 := by rcases hij with ⟨h1,h2⟩|⟨h1,h2⟩ <;> omega
    change sq (sub (corner (Q j) l) (corner (Q j) k))=
      sq (sub (corner (mapTriangle (normalize s t) (P j)) l) (corner (mapTriangle (normalize s t) (P j)) k))
    rw [corner_map,corner_map,normalize_squared_distance s t hnd hgram]
    exact exterior_order_metric x src hx mask hr o href q hq ordE hE CanB.e0 j hj k l
  have hh : ∀ i j, Adj (selEdges (srcN x) e upperV) i j → ∃ a b c d : Fin 3, c≠d ∧
      corner (Q i) a=corner (Q j) c ∧ corner (Q i) b=corner (Q j) d ∧
      corner (R i) a=corner (R j) c ∧ corner (R i) b=corner (R j) d ∧
      Opposite (corner (Q j) c) (corner (Q j) d)
        (corner (Q i) (remaining a b)) (corner (Q j) (remaining c d)) ∧
      Opposite (corner (R j) c) (corner (R j) d)
        (corner (R i) (remaining a b)) (corner (R j) (remaining c d)) := by
    intro i j h
    obtain ⟨z,hz,hbit,hnp,hf,hg,hij⟩ := upper_selected_witness _ _ i j h
    obtain ⟨a,b,c,d,hab,hcd,hqa,hqb,hpa,hpb,hqo,hpo⟩ :=
      upper_hinge_beforeD2 x src hx mask hr o href q hq ordE hE z hz hnp
        (actual_exterior_bit _ mask e he z hz hbit) hf hg
    have hra : corner (R (I0 z).1) a=corner (R (I0 z).2) c := by
      simp only [R,corner_map]
      exact congrArg (normalize s t) hpa
    have hrb : corner (R (I0 z).1) b=corner (R (I0 z).2) d := by
      simp only [R,corner_map]
      exact congrArg (normalize s t) hpb
    have hro : Opposite (corner (R (I0 z).1) a) (corner (R (I0 z).1) b)
        (corner (R (I0 z).1) (remaining a b)) (corner (R (I0 z).2) (remaining c d)) := by
      simpa only [R,P,corner_map] using normalize_opposite s t hnd hgram _ _ _ _ hpo
    rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨a,b,c,d,hcd,hqa,hqb,hra,hrb,?_,?_⟩
      · change Opposite (corner (Q (I0 z).2) c) (corner (Q (I0 z).2) d)
          (corner (Q (I0 z).1) (remaining a b)) (corner (Q (I0 z).2) (remaining c d))
        change corner (Q (I0 z).1) a=corner (Q (I0 z).2) c at hqa
        change corner (Q (I0 z).1) b=corner (Q (I0 z).2) d at hqb
        rw [← hqa,← hqb]
        exact hqo
      · simpa only [← hra,← hrb] using hro
    · exact ⟨c,d,a,b,hab,hqa.symm,hqb.symm,hra.symm,hrb.symm,
        opposite_symm _ _ _ _ hqo,opposite_symm _ _ _ _ hro⟩
  intro f hf
  obtain ⟨i,hi,hreach⟩ := upper_port_reach_beforeD2 (srcN x) (Val.srcN_pos x src hx) e hd f hf
  exact hinge_graph_unique (Adj (selEdges (srcN x) e upperV)) Q R (bridgeFace i)
    (upper_port_placement_beforeD2 x src hx mask hr o href q hq hpatch ordS ordE hS hE e he hd i hi) hm hh f hreach

end
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase

#print axioms ConvexUnfolding.SectionJ.TheoremT.SourcePhase.upper_placement_beforeD2
