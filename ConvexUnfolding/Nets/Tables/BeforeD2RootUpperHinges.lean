module
public import ConvexUnfolding.Nets.Tables.BeforeD2RootUpperReach
public import ConvexUnfolding.Nets.TheoremT.ExteriorHinges
public import ConvexUnfolding.Nets.TheoremT.PortPlacement
public import ConvexUnfolding.Nets.Canonical.DecodeE0

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Actual upper hinges before D2

The three bridge triangles use the retained ports supplied by the partial
forest. At each subsequent retained upper hinge the literal face labels
identify both endpoint corners. The nominal upper coordinates are independent
of the exterior word; e0 supplies one fixed representation of these same
coordinates for every actual mask.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib.CT
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

noncomputable section

theorem upper_port_placement_beforeD2 (x : W) (src : BinarySource.Source)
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
    (hE : ∀ f, f<1797 → ∀ k : Fin 3,
      Labels.recordLabel x mask (exteriorTreeFace x mask f) ((ordE f).index k)=
        Labels.labelAt ((extFaces (srcN x)).getD f (0,0,0)) k)
    (e : W) (he : extPart 2697 (extPos (srcN x)) mask=e) (hd : DecodeBeforeD2 (srcN x) e)
    (i : Nat) (hi : i<3) :
    permute (ordE (bridgeFace i)) (q (exteriorTreeFace x mask (bridgeFace i)))=
      mapTriangle (normalize (SourceFlat.face (srcN x) (refP o) 0)
        (permute (ordS 0) (q (Labels.faceInTree x mask 0))))
        (nominalLayout (refP o) (srcN x) CanB.e0 (bridgeFace i)) := by
  let s := SourceFlat.face (srcN x) (refP o) 0
  let t := permute (ordS 0) (q (Labels.faceInTree x mask 0))
  have hnd : Nondegenerate s := by
    have hp := SourceFlat.reference_source_positive coeffHeight x src hx o href 0 (by omega)
    change orient s.a s.b s.c≠0
    exact Rat.ne_of_gt hp
  have hgram : RootGram s t := rootGram_of_corner_metrics t s
    (source_order_metric x src hx mask hr o q hq ordS hS 0 (by omega))
  have hs := source_placement_for_orders x src hx mask hr o href q hq hpatch ordS hS
  have hf := (source_port_labels (srcN x) (Val.srcN_pos x src hx) i hi).1
  have hg : bridgeFace i<1797 := Nat.lt_trans (port_faces_upper i hi) (by decide)
  have hport := (decodedForest_beforeD2 (srcN x) (Val.srcN_pos x src hx) e hd).2.1 i hi
  rw [port_eq (srcN x) i hi, ← he] at hport
  unfold extPart at hport
  rw [bit_ofFn _ _ (E0_port i hi).2] at hport
  obtain ⟨a,b,c,d,hab,hcd,hqa,hqb,hpa,hpb,hqo,hpo⟩ :=
    port_order_hinges x src hx mask hr o href q hq ordS ordE hS hE CanB.e0
      (CanB.decode_e0_all _ (Val.srcN_pos x src hx)) i hi hport
  change permute (ordE (bridgeFace i)) (q (exteriorTreeFace x mask (bridgeFace i)))=
    mapTriangle (normalize s t) (nominalLayout (refP o) (srcN x) CanB.e0 (bridgeFace i))
  refine placed_triangle_unique _ _ c d hcd ?_ ?_ ?_
    (corner (permute (ordS (portFace (srcN x) i))
      (q (Labels.faceInTree x mask (portFace (srcN x) i)))) (remaining a b)) ?_ ?_
  · rw [← hqa,hs _ hf,corner_map,corner_map,hpa]
  · rw [← hqb,hs _ hf,corner_map,corner_map,hpb]
  · intro k l
    rw [corner_map,corner_map,normalize_squared_distance s t hnd hgram]
    exact exterior_order_metric x src hx mask hr o href q hq ordE hE CanB.e0 _ hg k l
  · simpa only [hqa,hqb] using hqo
  · rw [hs _ hf]
    simpa only [corner_map,hpa,hpb] using normalize_opposite s t hnd hgram _ _ _ _ hpo

theorem upper_hinge_beforeD2 (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (q : Nat → Triangle Rat)
    (hq : ConvexUnfolding.SectionJ.Fib.RefTreeGeometry
      (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (ord : Nat → Order) (hord : ExteriorOrderLabels x mask ord)
    (z : Nat) (hz : z < 2697) (hnp : isPortB (E0 z) = false)
    (hbit : mask.getD (extPos (srcN x) z) false = true)
    (hfu : (I0 z).1 < 561) (hgu : (I0 z).2 < 561) :
    let Q := fun f => permute (ord f) (q (exteriorTreeFace x mask f))
    let P := nominalLayout (refP o) (srcN x) CanB.e0
    let f := (I0 z).1
    let g := (I0 z).2
    ∃ a b c d : Fin 3, a≠b ∧ c≠d ∧
      corner (Q f) a=corner (Q g) c ∧ corner (Q f) b=corner (Q g) d ∧
      corner (P f) a=corner (P g) c ∧ corner (P f) b=corner (P g) d ∧
      Opposite (corner (Q f) a) (corner (Q f) b)
        (corner (Q f) (remaining a b)) (corner (Q g) (remaining c d)) ∧
      Opposite (corner (P f) a) (corner (P f) b)
        (corner (P f) (remaining a b)) (corner (P g) (remaining c d)) := by
  intro Q P f g
  obtain ⟨a,b,c,d,hab,hcd,ha,hb,hc,hd⟩ := exterior_edge_corners (srcN x) z hz hnp
  have fab := ha.trans hc.symm
  have fbd := hb.trans hd.symm
  have hG : FieldGlued (trF (Labels.mesh x) mask)
      (DeterministicTreeChecker.parent (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.left (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.right (trIn (Labels.mesh x) mask))
      (fun i k => corner (q i) k) := by
    intro t ht0 htt
    exact ⟨(hq.1 t ht0 htt).2.1,(hq.1 t ht0 htt).2.2⟩
  refine ⟨a,b,c,d,hab,hcd,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Q,corner_permute] using
      exterior_order_field_shared x src hx mask hr _ hG ord hord z hz hnp hbit a c fab
  · simpa only [Q,corner_permute] using
      exterior_order_field_shared x src hx mask hr _ hG ord hord z hz hnp hbit b d fbd
  · simpa only [P,upper_nominal_corner _ _ _ f hfu,upper_nominal_corner _ _ _ g hgu] using
      congrArg (refP o) fab
  · simpa only [P,upper_nominal_corner _ _ _ f hfu,upper_nominal_corner _ _ _ g hgu] using
      congrArg (refP o) fbd
  · exact exterior_order_opposite_edge x src hx mask hr o q hq ord hord z hz hnp hbit a b c d hab hcd ha hb hc hd
  · apply nominal_hinge_opposite _ _ CanB.e0 (actual_footprint coeffHeight x src hx o href)
      (CanB.decode_e0_all _ (Val.srcN_pos x src hx)) z hz hnp a b c d hab hcd
    · rw [upper_face_layout _ _ _ _ (upper_not_in_parts _ _ _ hfu),
        upper_face_layout _ _ _ _ (upper_not_in_parts _ _ _ hgu)]
      exact fab
    · rw [upper_face_layout _ _ _ _ (upper_not_in_parts _ _ _ hfu),
        upper_face_layout _ _ _ _ (upper_not_in_parts _ _ _ hgu)]
      exact fbd

end
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase

#print axioms ConvexUnfolding.SectionJ.TheoremT.SourcePhase.upper_port_placement_beforeD2
#print axioms ConvexUnfolding.SectionJ.TheoremT.SourcePhase.upper_hinge_beforeD2
