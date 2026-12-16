module

public import ConvexUnfolding.Nets.Unfoldings.SourceCutThreshold
public import ConvexUnfolding.Nets.Unfoldings.SourceCutMass
public import ConvexUnfolding.Nets.Unfoldings.SourceCutCorners

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The two actual checker faces at the bad-block cut

Both permutations, every corner value, and all four positive side
determinants refer to the field and geometry returned by the common
source-frame theorem.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development.SourceCut
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
  ConvexUnfolding.SectionI.Fib.CP ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
  ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionB.FiniteSchedule

noncomputable section

theorem actual_cutDev (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference Ext.coeffHeight x=some o)
    (Bod Lay : Nat → Triangle Rat) (ord : Nat → Order) (U : Nat → Fin 3 → Point Rat)
    (hord : ∀ f, f≤2*srcN x → ∀ j : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index j)=
        SourceFlat.label (srcN x) f j)
    (hflat : ∀ f, f≤2*srcN x → permute (ord f) (Lay (Labels.faceInTree x mask f))=
        SourceFlat.face (srcN x) (Ext.refP o) f)
    (hccw : ∀ f, f≤2*srcN x →
        0<orient (permute (ord f) (Bod (Labels.faceInTree x mask f))).a
          (permute (ord f) (Bod (Labels.faceInTree x mask f))).b
          (permute (ord f) (Bod (Labels.faceInTree x mask f))).c)
    (hs : FieldStrain (2*srcN x+1) (SourceFlat.face (srcN x) (Ext.refP o))
      (fun f j => Ext.refH o (SourceFlat.label (srcN x) f j)) 0 (sourceCornerField x mask ord U))
    (rest : Nat → Nat → Nat) (k r : Nat) (hk : k+2≤srcN x) (hr01 : r=0 ∨ r=1) :
    let N := srcN x
    let T := srcT x
    let L := compressionBits (Ext.coeffHeight x)
    let gi := Labels.faceInTree x mask
    let R := 16*power (bitLength (1799+2*N))
    let C := CT.C5 Ext.coeffHeight x o 4 R ((Labels.recordInput x mask).length-1)
    CB.CutDev (Labels.mesh x) mask Bod Lay U 4 C (Ext.refP o) (treeVertexField x mask U)
      (fun a b => gi (DS.lfP N rest a b)) [285+k,285+k+1] (DS.nbS N) (285+k) r
      (CB.muB N T L) := by
  intro N T L gi R C
  let l := DS.lfP N rest (285+k) r
  let g := DS.lfP N rest r (285+k)
  obtain ⟨hl,hg,hlg,a,b,ha,hb,ha0,ha1,hb0,hb1⟩ := root_cut_orders N rest k r hk hr01
  have hn : 0<N := Val.srcN_pos x src hx
  have ht : 0<T := by
    obtain ⟨_,_,_,hT,_,hp,_,_⟩ := reference_source_data Ext.coeffHeight x src hx o href
    change 0<srcT x
    omega
  let s := cornerOrder (ord l) a
  let t := cornerOrder (ord g) b
  have hsP : Perm3 s := cornerOrder_perm _ _
  have htP : Perm3 t := cornerOrder_perm _ _
  have sz (f : Nat) (hf : f≤2*N) : f<Ext.nFaces (srcN x) := by
    change f≤2*srcN x at hf
    unfold Ext.nFaces
    omega
  have idx (f : Nat) (hf : f≤2*N) : gi f < (Labels.recordInput x mask).length :=
    full_face_tree_lt x src hx mask hr f (sz f hf)
  have cornerData (f : Nat) (hf : f≤2*N) (j : Fin 3) :
      corner (Lay (gi f)) ((ord f).index j)=Ext.refP o (SourceFlat.label N f j) ∧
      U (gi f) ((ord f).index j)=treeVertexField x mask U (gi f) (SourceFlat.label N f j) := by
    constructor
    · rw [←corner_permute,hflat f hf,SourceFlat.corner_face]
    · unfold treeVertexField
      rw [←hord f hf j]
      exact (CT.uOf_corner (Labels.recordLabel x mask) U (gi f)
        (Labels.record_labels_distinct x src hx mask hr _ (idx f hf)) _).symm
  have hA := cornerData l hl a.first
  have hB := cornerData l hl a.second
  have hD := cornerData g hg b.first
  have hE := cornerData g hg b.second
  change SourceFlat.label N l a.first=285+k at ha0
  change SourceFlat.label N l a.second=r at ha1
  change SourceFlat.label N g b.first=r at hb0
  change SourceFlat.label N g b.second=285+k at hb1
  rw [ha0] at hA
  rw [ha1] at hB
  rw [hb0] at hD
  rw [hb1] at hE
  have hlt : gi l≠gi g := fun he => hlg
    (full_face_tree_injective x src hx mask hr l g (sz l hl) (sz g hg) he)
  have hcount := Nat.le_of_eq (Labels.record_count x src hx mask hr)
  have hC : C < sideFloor N T L := c5_lt_cut_side_floor Ext.coeffHeight x src hx o href 4 R _
    (by decide) (by decide) (Rat.mul_nonneg (by decide) (power_nonneg _)) Rat.le_refl
    (body7_depth_bound Ext.coeffHeight x o _ hcount)
  let lam := lambda N T L
  let A := areaFloor N T L
  have hlam := lambda_bounds N T L hn ht
  have hfloor : C < lam*A := by
    have hm := sideFloor_lt_lambda_area N T L hn ht
    change sideFloor N T L < lam*A at hm
    grind
  have areas (f : Nat) (hf : f≤2*N) (q : Order) (hq : cyclicOrder q) :
      let p := pt (Lay (gi f)) (cornerOrder (ord f) q)
      A < orient p.a p.b p.c := by
    dsimp only
    rw [cornerOrder_area _ _ _ hq,hflat f hf]
    exact reference_source_area Ext.coeffHeight x src hx o href f hf
  have actual (f : Nat) (hf : f≤2*N) (q : Order) (hq : cyclicOrder q) :
      let p := pt (Bod (gi f)) (cornerOrder (ord f) q)
      0 < orient p.a p.b p.c := by
    dsimp only
    rw [cornerOrder_area _ _ _ hq]
    exact hccw f hf
  have both (v : Rat) (hv : A<v) : C<lam*v ∧ C<(1-lam)*v := by
    have h0 : 0<lam := hlam.1
    have h1 : lam<1/2 := hlam.2
    have hp : 0<A := (areaFloor_bounds N T L hn ht).1
    have hsmall := Rat.mul_lt_mul_of_pos_left hv h0
    have hlarge := Rat.mul_le_mul_of_nonneg_right (show lam≤1-lam by grind)
      (show 0≤v by grind)
    grind
  have hleft := both _ (areas l hl a ha)
  have hright := both _ (areas g hg b hb)
  have hlr : (pt (Lay (gi l)) s).a=(pt (Lay (gi g)) t).b := hA.1.trans hE.1.symm
  have hrl : (pt (Lay (gi l)) s).b=(pt (Lay (gi g)) t).a := hB.1.trans hD.1.symm
  have left := cut_two_sides Lay (gi l) (gi g) s t hsP htP hlr hrl lam (1-lam) C
    (by grind) hleft.2 hleft.1
  have right := cut_two_sides Lay (gi g) (gi l) t s htP hsP hrl.symm hlr.symm (1-lam) lam C
    (by grind) hright.1 hright.2
  exact ⟨1,lam,s,t,by decide,cut_pair_curvature_bound x src hx mask hr o href ord U hord hs rest k hk,
    idx l hl,idx g hg,hlt,hsP,htP,hA.1,hB.1,hD.1,hE.1,hA.2,hB.2,hD.2,hE.2,
    hlam.1,by change lam<1; have h : lam<1/2 := hlam.2; grind,lambda_budget N T L hn ht,by decide,
    actual l hl a ha,actual g hg b hb,left.1,left.2,right.1,right.2⟩

#print axioms actual_cutDev
end
end ConvexUnfolding.SectionJ.Development.SourceCut
