module
public import ConvexUnfolding.Nets.Tables.BeforeD2RootCandidateFaces
public import ConvexUnfolding.Nets.TheoremT.ExteriorFieldGlue
public import ConvexUnfolding.Nets.Unfoldings.SourceCutThreshold
public import ConvexUnfolding.Nets.Unfoldings.SourceCutCorners

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Corner orders, body orientation, and side determinants for the root crosscut
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.RootCutGeometry

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.CP ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionB.FiniteSchedule
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

noncomputable section

theorem directed_order (t : Nat × Nat × Nat) (a b : Nat) (h : DF.dirIn t a b = true) :
    ∃ ord : Order, SourceCut.cyclicOrder ord ∧ Labels.labelAt t ord.first = a ∧
      Labels.labelAt t ord.second = b := by
  simp only [DF.dirIn, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (h|h)|h
  · exact ⟨.abc,Or.inl rfl,h.1,h.2⟩
  · exact ⟨.bca,Or.inr (Or.inl rfl),h.1,h.2⟩
  · exact ⟨.cab,Or.inr (Or.inr rfl),h.1,h.2⟩

/-- The finite-height side budget of the actual constructor also works for its fixed root faces. -/
theorem root_side_budget (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference Ext.coeffHeight x=some o) :
    let N := srcN x
    let T := srcT x
    let L := compressionBits (Ext.coeffHeight x)
    let R := 16*power (bitLength (1799+2*N))
    let C := CT.C5 Ext.coeffHeight x o 4 R ((Labels.recordInput x mask).length-1)
    C < SourceCut.lambda N T L * (1/power 150) := by
  intro N T L R C
  have hn : 0<N := Val.srcN_pos x src hx
  have ht : 0<T := by
    obtain ⟨_,_,_,hT,_,hp,_,_⟩ := reference_source_data Ext.coeffHeight x src hx o href
    change 0<srcT x
    omega
  have hcount := Nat.le_of_eq (Labels.record_count x src hx mask hr)
  have hC : C < SourceCut.sideFloor N T L := SourceCut.c5_lt_cut_side_floor Ext.coeffHeight
    x src hx o href 4 R _ (by decide) (by decide) (Rat.mul_nonneg (by decide) (power_nonneg _))
    Rat.le_refl (body7_depth_bound Ext.coeffHeight x o _ hcount)
  have hsmall := SourceCut.sideFloor_lt_lambda_area N T L hn ht
  have hbound := Rat.mul_le_mul_of_nonneg_left (SourceCut.areaFloor_bounds N T L hn ht).2
    (Rat.le_of_lt (SourceCut.lambda_bounds N T L hn ht).1)
  grind

set_option maxRecDepth 10000 in
theorem actual_root_cut_sides (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference Ext.coeffHeight x=some o)
    (Bod Lay : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (ord : Nat → Order)
    (hord : ExteriorOrderLabels x mask ord)
    (hplace : ∀ f, f<561 → ∀ k : Fin 3,
      corner (Lay (exteriorTreeFace x mask f)) ((ord f).index k) =
        Ext.refP o (Labels.labelAt ((extFaces (srcN x)).getD f (0,0,0)) k))
    (C Γ lam : Rat) (hlam : 0<lam) (hlam' : lam<1/2) (hC : C<lam*(1/power 150))
    (hcor : CorTF (Labels.recordInput x mask).length Bod Lay U (AdmW 4) C Γ)
    (c y : Nat) (hc : c=0 ∨ c=1 ∨ c=2) (hy : y ∈ G4.candidates c) :
    let l := Labels.faceInTree x mask (ST.lfR (srcN x) c y)
    let g := Labels.faceInTree x mask (ST.lfR (srcN x) y c)
    let P := Ext.refP o
    let u := treeVertexField x mask U
    ∃ s t : P3,
      l<(Labels.recordInput x mask).length ∧ g<(Labels.recordInput x mask).length ∧ l≠g ∧
      Perm3 s ∧ Perm3 t ∧
      corner (Lay l) s.1 = P c ∧ corner (Lay l) s.2.1 = P y ∧
      corner (Lay g) t.1 = P y ∧ corner (Lay g) t.2.1 = P c ∧
      U l s.1 = u l c ∧ U l s.2.1 = u l y ∧ U g t.1 = u g y ∧ U g t.2.1 = u g c ∧
      0 < orient (pt (Bod l) s).a (pt (Bod l) s).b (pt (Bod l) s).c ∧
      0 < orient (pt (Bod g) t).a (pt (Bod g) t).b (pt (Bod g) t).c ∧
      C < Dval Lay l g (place s H2W.e1) (place s H2W.e2) (place t (lam,1-lam,0)) ∧
      C < Dval Lay l g (place s H2W.e2) (place s H2W.e0) (place t (lam,1-lam,0)) ∧
      C < Dval Lay g l (place t H2W.e1) (place t H2W.e2) (place s (1-lam,lam,0)) ∧
      C < Dval Lay g l (place t H2W.e2) (place t H2W.e0) (place s (1-lam,lam,0)) := by
  let N := srcN x
  let L := DF.lfE c y
  let G := DF.lfE y c
  let I := exteriorTreeFace x mask
  obtain ⟨hlidx,hgidx,hl,hLc,hg,hGc,hne⟩ := candidate_face_indices N c y hc hy
  dsimp only
  rw [hlidx,hgidx]
  change ∃ s t : P3, I L < _ ∧ I G < _ ∧ I L ≠ I G ∧ _
  obtain ⟨_,_,_,_,_,_,hLa,hGa⟩ := candidate_geometry N c y hc hy
  obtain ⟨a,ha,ha0,ha1⟩ := directed_order (F0 L) c y hLc
  obtain ⟨b,hb,hb0,hb1⟩ := directed_order (F0 G) y c hGc
  let s := SourceCut.cornerOrder (ord L) a
  let t := SourceCut.cornerOrder (ord G) b
  have sp : Perm3 s := SourceCut.cornerOrder_perm _ _
  have tp : Perm3 t := SourceCut.cornerOrder_perm _ _
  have idx (f : Nat) (hf : f<561) : I f < (Labels.recordInput x mask).length :=
    exterior_tree_lt x src hx mask hr f (by omega)
  have corners (f : Nat) (hf : f<561) (k : Fin 3) :
      corner (Lay (I f)) ((ord f).index k) = Ext.refP o (Labels.labelAt (F0 f) k) ∧
      U (I f) ((ord f).index k) = treeVertexField x mask U (I f) (Labels.labelAt (F0 f) k) := by
    have hu := upper_face_unshifted N f hf
    constructor
    · have p := hplace f hf k
      change corner (Lay (I f)) ((ord f).index k) =
        Ext.refP o (Labels.labelAt ((extFaces N).getD f (0,0,0)) k) at p
      rw [hu] at p
      exact p
    · have hh := hord f (by omega) k
      change Labels.recordLabel x mask (I f) ((ord f).index k) =
        Labels.labelAt ((extFaces N).getD f (0,0,0)) k at hh
      rw [hu] at hh
      unfold treeVertexField
      rw [← hh]
      exact (CT.uOf_corner (Labels.recordLabel x mask) U _ (Labels.record_labels_distinct x src hx
        mask hr _ (idx f hf)) _).symm
  have area (f : Nat) (hf : f<561) (p : Order) (hp : SourceCut.cyclicOrder p) :
      let z := pt (Lay (I f)) (SourceCut.cornerOrder (ord f) p)
      orient z.a z.b z.c = tableArea f := by
    dsimp only
    rw [SourceCut.cornerOrder_area _ _ _ hp]
    change orient (corner (Lay (I f)) ((ord f).index 0)) (corner (Lay (I f)) ((ord f).index 1))
      (corner (Lay (I f)) ((ord f).index 2))=_
    rw [(corners f hf 0).1,(corners f hf 1).1,(corners f hf 2).1]
    exact upper_reference_area x src hx o href f hf
  have Ll := candidate_side_margins C lam _ hlam hlam' hC hLa
  have Gg := candidate_side_margins C lam _ hlam hlam' hC hGa
  rw [←area L hl a ha] at Ll
  rw [←area G hg b hb] at Gg
  have A := corners L hl a.first
  have B := corners L hl a.second
  have D := corners G hg b.first
  have E := corners G hg b.second
  rw [ha0] at A
  rw [ha1] at B
  rw [hb0] at D
  rw [hb1] at E
  have hab : (pt (Lay (I L)) s).a=(pt (Lay (I G)) t).b := A.1.trans E.1.symm
  have hba : (pt (Lay (I L)) s).b=(pt (Lay (I G)) t).a := B.1.trans D.1.symm
  have lr := SourceCut.cut_two_sides Lay (I L) (I G) s t sp tp hab hba lam (1-lam) C
    (by grind) Ll.2.2 Ll.2.1
  have rl := SourceCut.cut_two_sides Lay (I G) (I L) t s tp sp hba.symm hab.symm (1-lam) lam C
    (by grind) Gg.2.1 Gg.2.2
  exact ⟨s,t,idx L hl,idx G hg,fun he => hne (exterior_tree_injective x src hx mask hr
    L G (by omega) (by omega) he),sp,tp,A.1,B.1,D.1,E.1,A.2,B.2,D.2,E.2,
    body_oriented_of_area _ Bod Lay U C Γ hcor (I L) (idx L hl) s sp Ll.1,
    body_oriented_of_area _ Bod Lay U C Γ hcor (I G) (idx G hg) t tp Gg.1,lr.1,lr.2,rl.1,rl.2⟩

end
end ConvexUnfolding.SectionK.RootCutGeometry

#print axioms ConvexUnfolding.SectionK.RootCutGeometry.root_side_budget
#print axioms ConvexUnfolding.SectionK.RootCutGeometry.actual_root_cut_sides
