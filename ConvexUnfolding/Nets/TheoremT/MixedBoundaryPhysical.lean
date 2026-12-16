module
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryReference
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryOrders

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Boundary crossings in actual checker records

The common placement can reverse orientation. All three sides use the same
determinant sign, and each paid side is transferred on the actual unfolding.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.H2W
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionK.SourcePairs ConvexUnfolding.SectionK.ExteriorGrid
noncomputable section

theorem transfer_corner (F : Nat) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2) (C Γ : Rat)
    (hT : CorTF F X Lay V (AdmW 4) C Γ) (f g : Nat) (hf : f<F) (hg : g<F)
    (a b c : Fin 3) (σ : Rat) (hσ : σ=1 ∨ σ= -1)
    (h : C<σ*orient (corner (Lay f) a) (corner (Lay f) b) (corner (Lay g) c)) :
    0<σ*orient (corner (X f) a) (corner (X f) b) (corner (X g) c) := by
  have flip (q : Nat → Triangle Rat) : orient (corner (q f) b) (corner (q f) a) (corner (q g) c)=
      -orient (corner (q f) a) (corner (q f) b) (corner (q g) c) := by unfold orient; grind
  have trans (a b : Fin 3) (hp : C<orient (corner (Lay f) a) (corner (Lay f) b) (corner (Lay g) c)) :
      0<orient (corner (X f) a) (corner (X f) b) (corner (X g) c) := by
    have w (n : Fin 3) := FwdB2.admW_U3 4 (by decide) _ (cornerWeight_mem n)
    have cp := hT.1 f g _ _ _ hf hg (w a) (w b) (w c)
    simp only [dval_orient,carry_weight] at cp
    exact cp hp
  rcases hσ with rfl|rfl
  · simpa only [Rat.one_mul] using trans a b (by simpa only [Rat.one_mul] using h)
  · have hh := trans b a (by rw [flip]; grind)
    rw [flip] at hh
    grind

theorem frame_corner (F : Nat) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2) (C Γ : Rat)
    (hT : CorTF F X Lay V (AdmW 4) C Γ) (f g : Nat) (hf : f<F) (hg : g<F)
    (s t : Triangle Rat) (hs : Nondegenerate s) (hg0 : RootGram s t)
    (A B : Triangle Rat) (a b : Order)
    (ha : ∀ k, corner (Lay f) (a.index k)=normalize s t (corner A k))
    (hb : ∀ k, corner (Lay g) (b.index k)=normalize s t (corner B k))
    (i j k : Fin 3) (σ : Rat) (hσ : σ=1 ∨ σ= -1)
    (hp : C<σ*orient (corner A i) (corner A j) (corner B k)) :
    let χ := orient t.a t.b t.c/orient s.a s.b s.c
    0<(σ*χ)*orient (corner (X f) (a.index i)) (corner (X f) (a.index j)) (corner (X g) (b.index k)) := by
  intro χ
  have hχ : χ=1 ∨ χ= -1 := normalize_sign s t hs hg0
  have sgn : σ*χ=1 ∨ σ*χ= -1 := by rcases hχ with h|h <;> rcases hσ with h'|h' <;> rw [h,h'] <;> decide +kernel
  apply transfer_corner F X Lay V C Γ hT f g hf hg _ _ _ (σ*χ) sgn
  rw [ha,ha,hb,normalize_orient s t hs hg0]
  change C<(σ*χ)*(χ*orient (corner A i) (corner A j) (corner B k))
  rcases hχ with h|h <;> rw [h] <;> grind

private theorem positive_cycle (S : Triangle Rat) (n : Fin 3) (h : 0<orient S.a S.b S.c) :
    0<orient (corner S n) (corner S (ccNext n)) (corner S (ccNext (ccNext n))) := by
  rcases fin3_cases n with rfl|rfl|rfl
  · exact h
  · change 0<orient S.b S.c S.a
    unfold orient at h ⊢; grind only
  · change 0<orient S.c S.a S.b
    unfold orient at h ⊢; grind only

private theorem neg_positive (r : Rat) (h : 0< -r) : r<0 := by grind

theorem actual_boundary_crossing (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2) (C Γ : Rat)
    (hD : SectionJ.Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (hBody : FacePairs.BodyBound x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ) (hC : C<sideGap x) :
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    let N := srcN x
    let fi := Labels.faceInTree x M
    ∃ (ord : Nat → Order) (χ : Rat), (χ=1 ∨ χ= -1) ∧
      BoundaryGlued N (fun f k => corner (X (fi f)) ((ord f).index k)) ∧
      ∀ k g i (j : Fin 3), (k=0 ∨ k=1 ∨ k=4) → g<561 → (k,g,i,j.val)∈boundaryWitnesses →
      ∀ n : Fin 3,
        let f := boundaryFace N k
        let q := g+(2*N+1)
        let r := χ*orient (corner (X (fi f)) ((ord f).index n)) (corner (X (fi f)) ((ord f).index (ccNext n)))
          (corner (X (fi q)) ((ord q).index j))
        0<χ*orient (corner (X (fi f)) ((ord f).index n)) (corner (X (fi f)) ((ord f).index (ccNext n)))
          (corner (X (fi f)) ((ord f).index (ccNext (ccNext n)))) ∧
          (if n.val=i then r<0 else 0<r) := by
  intro M N fi
  obtain ⟨o,s,t,ord,href,hs,hgram,hplace,hglue⟩ := physical_boundary_orders x src e σ β hfwd X Lay V C Γ hBody
  let χ := orient t.a t.b t.c/orient s.a s.b s.c
  refine ⟨ord,χ,normalize_sign _ _ hs hgram,hglue,?_⟩
  intro k g i j hk hg hrow n
  let f := boundaryFace N k
  let q := g+(2*N+1)
  have hn := Val.srcN_pos x src hfwd.1
  have hf : f≤2*N := boundary_face_le _ _ hn
  have hq : ¬q≤2*N := by dsimp [q]; omega
  have qsub : q-(2*N+1)=g := by dsimp [q]; omega
  have fbound : f<nFaces N := by unfold nFaces; omega
  have qbound : q<nFaces N := by dsimp [q,nFaces]; omega
  have sa (a : Fin 3) : corner (Lay (fi f)) ((ord f).index a)=normalize s t (corner (SourceFlat.face N (refP o) f) a) := by
    simpa only [referenceFace,show srcN x=N from rfl,hf,ite_true] using hplace f fbound a
  have ge (a : Fin 3) : corner (Lay (fi q)) ((ord q).index a)=normalize s t (corner (nominalLayout (refP o) N e g) a) := by
    simpa only [referenceFace,show srcN x=N from rfl,hq,ite_false,qsub] using hplace q qbound a
  have h := boundary_reference_margins x src hfwd.1 o href e hfwd.2.1 k g i j.val hk hg j.isLt hrow n
  have hr := Labels.forward_route x src hfwd.1 e σ β hfwd.2.1 hfwd.2.2.1 hfwd.2.2.2.1 hfwd.2.2.2.2
  obtain ⟨_,_,_,hT,_⟩ := hD.to_data
  have row := frame_corner _ X Lay V C Γ hT (fi f) (fi q)
    (full_face_tree_lt x src hfwd.1 M hr f fbound) (full_face_tree_lt x src hfwd.1 M hr q qbound)
    s t hs hgram _ _ _ _ sa ge n (ccNext n) j
  constructor
  · let S := SourceFlat.face N (refP o) f
    have cc := SourceFlat.reference_source_positive coeffHeight x src hfwd.1 o href f hf
    have hp : 0<orient (corner S n) (corner S (ccNext n)) (corner S (ccNext (ccNext n))) :=
      positive_cycle S n cc
    obtain ⟨_,_,hN,hT0,hn',ht',_⟩ := reference_source_data coeffHeight x src hfwd.1 o href
    rw [hN] at hn'; rw [hT0] at ht'
    let D := referenceDen x
    have hD : 0<D := Rat.mul_pos base_pos (factor_pos hn' ht' _)
    have grid (k : Fin 3) : Grid D (corner S k) := source_corner_grid x src hfwd.1 o href f hf k
    have reserve : sideGap x≤orient (corner S n) (corner S (ccNext n)) (corner S (ccNext (ccNext n))) :=
      Rat.le_trans (paid_side x hn' ht') (det_gap hD (grid_sub (grid (ccNext n)) (grid n))
      (grid_sub (grid (ccNext (ccNext n))) (grid n)) hp)
    have ha := frame_corner _ X Lay V C Γ hT (fi f) (fi f) (full_face_tree_lt x src hfwd.1 M hr f fbound)
      (full_face_tree_lt x src hfwd.1 M hr f fbound) s t hs hgram _ _ _ _ sa sa n (ccNext n)
      (ccNext (ccNext n)) 1 (Or.inl rfl) (by simpa only [Rat.one_mul] using Std.lt_of_lt_of_le hC reserve)
    simpa only [Rat.one_mul] using ha
  by_cases eq : n.val=i
  · simp only [eq,ite_true] at h ⊢
    have hp := row (-1) (Or.inr rfl) (by simpa only [Rat.neg_mul,Rat.one_mul] using Std.lt_of_lt_of_le hC h)
    change 0<((-1)*χ)*orient _ _ _ at hp
    simp only [Rat.neg_mul,Rat.one_mul] at hp
    exact neg_positive _ hp
  · simp only [eq,ite_false] at h ⊢
    have hp := row 1 (Or.inl rfl) (by simpa only [Rat.one_mul] using Std.lt_of_lt_of_le hC h)
    simpa only [Rat.one_mul] using hp

#print axioms actual_boundary_crossing
end
end ConvexUnfolding.SectionK.MixedFaces
