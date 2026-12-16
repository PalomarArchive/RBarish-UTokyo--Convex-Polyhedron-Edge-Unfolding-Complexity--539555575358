module
public import ConvexUnfolding.Nets.Tables.RootMassFaces
public import ConvexUnfolding.Nets.Tables.RootMassMagnitude
public import ConvexUnfolding.Nets.Tables.RootFixedStrain
public import ConvexUnfolding.Nets.TheoremT.TableGeometry
public import ConvexUnfolding.Nets.Heights.Retained

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The mass of the actual descendant stars

The same face-numbering and the same first-order field apply at source,
root and helper vertices, including edges between the patch and its ports.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.RootMass
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionG.SourcePatchLabels (Corner)
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.RootHelpers
noncomputable section

def faceLabel (N q : Nat) (k : Fin 3) : Nat := HGT.corner (CanB.FF N q) k.val

def triangle (N : Nat) (P : Nat → Q2) (q : Nat) : Triangle Rat :=
  ⟨P (faceLabel N q 0),P (faceLabel N q 1),P (faceLabel N q 2)⟩

theorem triangle_corner (N : Nat) (P : Nat → Q2) (q : Nat) (k : Fin 3) :
    corner (triangle N P q) k=P (faceLabel N q k) := by
  rcases CP.fin3 k with rfl|rfl|rfl <;> rfl

theorem literal_label (N q : Nat) (hq : q<561) (k : Fin 3) :
    faceLabel N (q+(2*N+1)) k=upperLabel N q k := by
  unfold faceLabel
  rw [full_face_exterior,Ext.extFaces_getD N q (by omega)]
  rcases CP.fin3 k with rfl|rfl|rfl <;> rfl

theorem tri_nondegenerate (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (q : Nat) (hq : q<2*srcN x+1+561) : Nondegenerate (triangle (srcN x) (refP o) q) := by
  let N := srcN x
  change Nondegenerate (triangle N (refP o) q)
  by_cases hf : q≤2*N
  · have hp := SourceFlat.reference_source_positive coeffHeight x src hx o href q hf
    change orient (refP o (CanB.FF N q).1) (refP o (CanB.FF N q).2.1) (refP o (CanB.FF N q).2.2)≠0
    rw [CanB.FF_src N q hf]
    exact Rat.ne_of_gt hp
  · let i := q-(2*N+1)
    have hi : i<561 := by dsimp [i,N] at *; omega
    have he : q=i+(2*N+1) := by dsimp [i]; omega
    rw [he]
    simpa only [triangle,literal_label N i hi,upperTriangle] using
      upper_nondegenerate N _ (actual_footprint _ x src hx o href) i hi

def FaceStrain (N : Nat) (P : Nat → Q2) (H : Nat → Rat) (u : Nat → Nat → Q2) : Prop :=
  ∀ q, q<2*N+1+561 → ∀ a b : Fin 3,
    let v := faceLabel N q a
    let w := faceLabel N q b
    2*dot (sub (P w) (P v)) (sub (u q w) (u q v))=(H w-H v)*(H w-H v)

theorem literal_strain (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (ord : Nat → Order) (U : Nat → Fin 3 → Q2)
    (hord : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k)=SourceFlat.label (srcN x) f k)
    (hs : FieldStrain (2*srcN x+1) (SourceFlat.face (srcN x) (refP o))
      (fun f k => refH o (SourceFlat.label (srcN x) f k)) 0 (sourceCornerField x mask ord U))
    (hu : UpperStrain (srcN x) (refP o) (refH o) (fun q => treeVertexField x mask U (exteriorTreeFace x mask q))) :
    FaceStrain (srcN x) (refP o) (refH o) (fun q => treeVertexField x mask U (Labels.faceInTree x mask q)) := by
  let N := srcN x
  intro q hq a b
  by_cases hf : q≤2*N
  · have hv (k : Fin 3) : treeVertexField x mask U (Labels.faceInTree x mask q) (SourceFlat.label N q k)=
        sourceCornerField x mask ord U q k :=
      (tree_source_corner_value x src hx mask hr ord U hord q hf k).trans
        (sourceU_corner N (Val.srcN_pos x src hx) _ q hf k)
    have lab (k : Fin 3) : faceLabel N q k=SourceFlat.label N q k := by
      rw [faceLabel,CanB.FF_src _ _ hf]; rfl
    simp only [←show N=srcN x from rfl,lab,hv]
    simpa only [SourceFlat.corner_face,Rat.zero_mul,Rat.add_zero] using hs q (by omega) a b
  · let i := q-(2*N+1)
    have hi : i<561 := by dsimp [i,N] at *; omega
    have he : q=i+(2*N+1) := by dsimp [i]; omega
    change 2*dot (sub (refP o (faceLabel N q b)) (refP o (faceLabel N q a)))
      (sub (treeVertexField x mask U (Labels.faceInTree x mask q) (faceLabel N q b))
        (treeVertexField x mask U (Labels.faceInTree x mask q) (faceLabel N q a)))=
      (refH o (faceLabel N q b)-refH o (faceLabel N q a))*
        (refH o (faceLabel N q b)-refH o (faceLabel N q a))
    rw [he,literal_label N i hi b,literal_label N i hi a]
    exact hu i hi a b

theorem incident_corners (N z w q : Nat) (hn : 1≤N) (hz : ST.Dom N z)
    (hw : w∈ST.nbAll N z) (hq : q=ST.lfR N z w ∨ q=ST.lfR N w z) :
    ∃ i j : Fin 3, i≠j ∧ faceLabel N q i=z ∧ faceLabel N q j=w := by
  have hp := Labels.star_pair_all N z hn hz w hw
  have he : SectionH.CountingExterior.ExteriorMesh.hasEdge (CanB.FF N q) (min z w,max z w)=true := by
    rcases hq with rfl|rfl
    · exact hp.2.2.2.1
    · exact hp.2.2.2.2
  obtain ⟨i,j,hi,hj,hij,h0,h1⟩ := hasEdge_corner _ _ he
  by_cases h : z≤w
  · exact ⟨⟨i,hi⟩,⟨j,hj⟩,fun e => hij (congrArg Fin.val e),h0.trans (Nat.min_eq_left h),
      h1.trans (Nat.max_eq_right h)⟩
  · exact ⟨⟨j,hj⟩,⟨i,hi⟩,fun e => hij (congrArg Fin.val e.symm),h1.trans (Nat.max_eq_left (by omega)),
      h0.trans (Nat.min_eq_right (by omega))⟩

theorem vertex_gram (N z : Nat) (hn : 1≤N) (hz : ST.Dom N z) (P : Nat → Q2) (H : Nat → Rat)
    (u : Nat → Nat → Q2) (hs : FaceStrain N P H u) (hnd : ∀ q, q<2*N+1+561 → Nondegenerate (triangle N P q)) :
    let g := fun q => gradient P H (CanB.FF N q)
    Hol.kap P u (ST.lfR N) z (ST.nbAll N z)=
      Hol.lsum (ST.nbAll N z) (fun w => det2 (g (ST.lfR N w z)) (g (ST.lfR N z w))/2) := by
  intro g
  refine labelled_star_gram P H u (ST.lfR N) z (ST.nbAll N z) (ST.disk_cyc N z hn hz).2
    (2*N+1+561) (faceLabel N) (triangle N P) (fun q => gradient P H (CanB.FF N q))
    (triangle_corner N P) hnd ?_ hs ?_
  · intro w hw q hq
    exact ⟨incident_upper_bound N z w q hn hz hw hq,incident_corners N z w q hn hz hw hq⟩
  · intro q hq a b
    exact HGT.gradient_dot_corners P H (CanB.FF N q) (hnd q hq) a.val b.val a.isLt b.isLt

theorem literal_mass (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (U : Nat → Fin 3 → Q2) (S : List Nat) (hsN : S.Nodup) (hdom : ∀ z∈S, ST.Dom (srcN x) z)
    (hs : FaceStrain (srcN x) (refP o) (refH o) (fun q => treeVertexField x mask U (Labels.faceInTree x mask q))) :
    Hol.lsum S (fun z => Hol.kap (refP o) (treeVertexField x mask U)
      (fun a b => Labels.faceInTree x mask (ST.lfR (srcN x) a b)) z (ST.nbAll (srcN x) z))
      ≤ SectionC.DyadicBounds.power (massExponent (Con.Cv o) (srcN x)) := by
  let N := srcN x
  let g := fun q => gradient (refP o) (refH o) (CanB.FF N q)
  have hn := Val.srcN_pos x src hx
  have card {l : List Nat} (h : l.Nodup) (hb : ∀ v∈l, v<901+N) : l.length≤901+N := by
    simpa using h.length_le_of_subset (l₂:=List.range (901+N)) (fun v hv => List.mem_range.mpr (hb v hv))
  apply mass_budget _ N S (ST.nbAll N) _ (fun z w => det2 (g (ST.lfR N w z)) (g (ST.lfR N z w))/2)
  · apply card hsN
    intro v hv
    have hd := hdom v hv
    unfold ST.Dom at hd
    dsimp [N]; omega
  · exact fun z hz => star_neighbor_count N z hn (hdom z hz)
  · intro z hz
    exact vertex_gram N z hn (hdom z hz) _ _ _ hs (tri_nondegenerate x src hx o href)
  · intro z hz w hw
    have hp := Labels.star_pair_all N z hn (hdom z hz) w hw
    have bounds (q : Nat) (hq : q<nFaces N) :=
      gradient_binary (refP o) (refH o) (Con.Cv o) (CanB.FF N q)
        (reference_coordinates o _ (full_corner_vertexCount _ x src hx o href q _ hq (Or.inl rfl)))
        (reference_coordinates o _ (full_corner_vertexCount _ x src hx o href q _ hq (Or.inr (Or.inl rfl))))
        (reference_coordinates o _ (full_corner_vertexCount _ x src hx o href q _ hq (Or.inr (Or.inr rfl))))
    exact curvature_row_bound _ _ _ (bounds _ hp.2.1) (bounds _ hp.1)

#print axioms literal_mass
end
end ConvexUnfolding.SectionK.RootMass
