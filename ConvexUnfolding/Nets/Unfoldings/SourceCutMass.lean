module

public import ConvexUnfolding.Nets.Unfoldings.SourceTreeField
public import ConvexUnfolding.Nets.Fibers.FwdRows

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Curvature budget of a bad-block pair in the actual tree field

Each entry of the positive source-curvature scan is bounded by its sum.
This suffices for the coarse constant in the cut witness.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development.SourceCut
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
  ConvexUnfolding.SectionI.Fib.Hol ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionC.SourcePlacementInputs
  ConvexUnfolding.SectionC.SourceCurvatureMargin

noncomputable section

theorem cut_pair_curvature_bound (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference Ext.coeffHeight x=some o)
    (ord : Nat → Order) (U : Nat → Fin 3 → Point Rat)
    (hord : ∀ f, f≤2*srcN x → ∀ j : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index j)=
        SourceFlat.label (srcN x) f j)
    (hs : FieldStrain (2*srcN x+1) (SourceFlat.face (srcN x) (Ext.refP o))
      (fun f j => Ext.refH o (SourceFlat.label (srcN x) f j)) 0 (sourceCornerField x mask ord U))
    (rest : Nat → Nat → Nat) (k : Nat) (hk : k+2≤srcN x) :
    lsum [285+k,285+k+1] (fun z => kap (Ext.refP o) (treeVertexField x mask U)
      (fun a b => Labels.faceInTree x mask (DS.lfP (srcN x) rest a b)) z (DS.nbS (srcN x) z))
      ≤ 24*1 := by
  let ks := referenceCurvatures Ext.coeffHeight x o
  obtain ⟨hlen,hpos,hsum⟩ := reference_curvature_bounds Ext.coeffHeight x src hx o href
  have ht : 0<srcT x := by
    obtain ⟨_,_,_,ht,_,hpos,_,_⟩ := reference_source_data Ext.coeffHeight x src hx o href
    omega
  have hm : 0<halfMass (srcT x) :=
    Scores.div_pos' nu_positive (Rat.mul_pos (by decide) (Rat.natCast_pos.mpr ht))
  have hall : ∀ q ∈ ks, 0≤q := by
    intro q hq
    have hq' := hpos q hq
    grind
  have bound (i : Nat) (hi : i<srcN x) :
      kap (Ext.refP o) (treeVertexField x mask U)
        (fun a b => Labels.faceInTree x mask (DS.lfP (srcN x) rest a b))
        (285+i) (DS.nbS (srcN x) (285+i)) < 4*nu := by
    rw [tree_source_curvature x src hx mask hr ord U hord (Ext.refP o) rest i hi,
      reference_source_kap_scan Ext.coeffHeight x src hx o href _ hs rest ks
        (reference_curvature_scan Ext.coeffHeight x src hx o href) i hi]
    have hlen' : ks.length=srcN x := hlen
    have hmem : ks.getD i 0 ∈ ks := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    have hb := FwdR.walk_sum ks (ks.getD i 0) hall ⟨ks.getD i 0,hmem,Rat.le_refl⟩
    change ks.sum<4*nu at hsum
    grind
  have h0 := bound k (by omega)
  have h1 := bound (k+1) (by omega)
  rw [show 285+(k+1)=285+k+1 by omega] at h1
  have hnu : 8*nu≤24 := by decide +kernel
  simp only [lsum,Rat.add_zero]
  grind

#print axioms cut_pair_curvature_bound
end
end ConvexUnfolding.SectionJ.Development.SourceCut
