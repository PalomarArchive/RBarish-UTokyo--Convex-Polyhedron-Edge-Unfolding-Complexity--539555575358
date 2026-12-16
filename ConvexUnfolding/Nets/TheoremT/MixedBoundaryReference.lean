module
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryCases
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryFaces
public import ConvexUnfolding.Nets.TheoremT.MixedSourceShape
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasPlacement

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The literal source-cap and exterior-corner crossing signs
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC.SourcePlacement
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development.SourceFlat
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionK.SourcePairs ConvexUnfolding.SectionK.ExteriorGrid

theorem fixed_source_points (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (k : Nat) (hk : k=0 ∨ k=1 ∨ k=4) :
    ∃ u v : Rat, (0≤u ∧ u≤1) ∧ (0≤v ∧ v≤1) ∧ ∀ n : Fin 3,
      corner (face (srcN x) (refP o) (boundaryFace (srcN x) k)) n=point (site (at3 (shape k) n.val)) u v := by
  let N := srcN x
  let T := srcT x
  let L := compressionBits (coeffHeight x)
  let P := refP o
  obtain ⟨_,_,hN,hT,hn,ht,_⟩ := reference_source_data coeffHeight x src hx o href
  rw [hN] at hn; rw [hT] at ht
  obtain ⟨p0,p1,p2⟩ := reference_roots coeffHeight x src hx o href
  have ps (i : Nat) (hi : i<N) : P (285+i)=(1/2,literalSourceY N T L i) := by
    simpa only [hN,hT] using Fib.SPos.refP_source coeffHeight x src hx o href i (by rw [hN]; exact hi)
  let v := parameter N T L (N-1)
  have p3 : P 285=(1/2,centerY) := by
    simpa only [Nat.add_zero,literalSourceY_eq,sourceY_first] using ps 0 hn
  have p5 : P (284+N)=point (site 5) 0 v := by
    rw [show 284+N=285+(N-1) by omega,ps (N-1) (by omega),(site_points 0 v).2.2.2.2.2]
    rw [show v=parameter N T L (N-1) from rfl,parameter_ordinate]
  obtain ⟨a,b,c,d,_⟩ := site_points 0 v
  have e0 : P 0=point (site 0) 0 v := p0.trans a.symm
  have e1 : P 1=point (site 1) 0 v := p1.trans b.symm
  have e2 : P 2=point (site 2) 0 v := p2.trans c.symm
  have e3 := p3.trans d.symm
  have g0 : SectionG.SourcePatchLabels.gen 2 285 N 0=(2,0,285) := gen_left N 0 hn
  have g1 : SectionG.SourcePatchLabels.gen 2 285 N 1=(1,2,285) := gen_right N 0 hn
  refine ⟨0,v,by decide,parameter_bounds N T L _ ht (by omega) hn,?_⟩
  intro n
  change corner (face N P (boundaryFace N k)) n=_
  rcases hk with rfl|rfl|rfl
  · change corner (face N P 0) n=_
    rw [corner_face,label,g0]
    rcases fin3_cases n with rfl|rfl|rfl <;> first | exact e2 | exact e0 | exact e3
  · change corner (face N P 1) n=_
    rw [corner_face,label,g1]
    rcases fin3_cases n with rfl|rfl|rfl <;> first | exact e1 | exact e2 | exact e3
  · change corner (face N P (2*N)) n=_
    rw [corner_face,label,gen_base N hn]
    rcases fin3_cases n with rfl|rfl|rfl <;> first | exact e0 | exact e1 | exact p5

def ccNext (n : Fin 3) : Fin 3 := ⟨(n.val+1)%3,Nat.mod_lt _ (by decide)⟩

theorem boundary_reference_margins (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (e : W) (hd : SectionH.CountingExterior.ExteriorDecode.decode (srcN x) e=true)
    (k f i j : Nat) (hk : k=0 ∨ k=1 ∨ k=4) (hf : f<561) (hj : j<3)
    (hr : (k,f,i,j)∈boundaryWitnesses) :
    let S := face (srcN x) (refP o) (boundaryFace (srcN x) k)
    let E := nominalLayout (refP o) (srcN x) e f
    ∀ n : Fin 3, let r := orient (corner S n) (corner S (ccNext n)) (corner E ⟨j,hj⟩)
      if n.val=i then sideGap x≤ -r else sideGap x≤r := by
  intro S E
  obtain ⟨u,v,hu,hv,hs⟩ := fixed_source_points x src hx o href k hk
  have hP := actual_footprint coeffHeight x src hx o href
  obtain ⟨m,hm,_,he⟩ := ExteriorAtlas.table_corner_placement _ _ e hP hd f (by omega)
  have six := hm.mpr hf
  let j' : Fin 3 := ⟨j,hj⟩
  have ep : corner E j'=point (extPt 6 (at3 (tabLabels f) j)) u v := by
    rw [show corner E j'=tableCorner _ _ e f j' from nominal_corner_table ..,exterior_points,
      show tabLabels f=F0 f from lkF f,←six]
    exact (he j').2
  have bnd : boundaryFace (srcN x) k≤2*srcN x :=
    boundary_face_le _ _ (Val.srcN_pos x src hx)
  obtain ⟨_,_,hN,hT,hn,ht,_⟩ := reference_source_data coeffHeight x src hx o href
  rw [hN] at hn; rw [hT] at ht
  let D := referenceDen x
  have hD : 0<D := Rat.mul_pos base_pos (factor_pos hn ht _)
  have gs (p : Fin 3) : Grid D (corner S p) := source_corner_grid x src hx o href _ bnd p
  have ge : Grid D (corner E j') := by
    change Grid D (corner (nominalLayout _ _ e f) j')
    rw [nominal_corner_table]
    exact exterior_corner_combined x src hx o href e f (by omega) j'
  have gap (a b : Fin 3) (h : 0<orient (corner S a) (corner S b) (corner E j')) :
      sideGap x≤orient (corner S a) (corner S b) (corner E j') :=
    Rat.le_trans (paid_side x hn ht) (det_gap hD (grid_sub (gs b) (gs a)) (grid_sub ge (gs a)) h)
  intro n
  have h := (boundary_signs k f i j hr u v hu hv).2.2 n.val n.isLt
  have hsn (a : Fin 3) : corner S a=point (site (at3 (shape k) a.val)) u v := hs a
  have sign : if n.val=i then orient (corner S n) (corner S (ccNext n)) (corner E j')<0 else
      0<orient (corner S n) (corner S (ccNext n)) (corner E j') := by
    rw [hsn n,hsn (ccNext n),ep]
    exact h
  by_cases ni : n.val=i
  · simp only [ni,ite_true] at sign ⊢
    have flip : -orient (corner S n) (corner S (ccNext n)) (corner E j')=
        orient (corner S (ccNext n)) (corner S n) (corner E j') := by unfold orient; grind
    change sideGap x≤ -orient (corner S n) (corner S (ccNext n)) (corner E j')
    rw [flip]
    apply gap
    rw [←flip]; grind
  · simp only [ni,ite_false] at sign ⊢
    exact gap _ _ sign

#print axioms boundary_reference_margins
end ConvexUnfolding.SectionK.MixedFaces
