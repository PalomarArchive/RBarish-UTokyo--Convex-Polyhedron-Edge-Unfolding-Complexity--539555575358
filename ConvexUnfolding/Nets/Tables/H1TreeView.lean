module

public import ConvexUnfolding.Nets.Tables.H1ActualFan
public import ConvexUnfolding.Nets.Tables.H1SignedFrame
public import ConvexUnfolding.Nets.Unfoldings.SourceCutCorners

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The actual tree rows restrict to all 137 faces in archived template order.
The two coordinate changes are inverse rigid normalization and, when required,
a reflection. Any overlap found in this local view is an overlap in the
original tree-indexed finite development.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionC ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.H1Cert ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionK.Saturation
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.Fib

private theorem h1_local_corT (F n : Nat) (i : Nat → Nat) (hi : ∀ q, q<n → i q<F)
    (X L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (A : Rat × Rat × Rat → Prop)
    (C Γ : Rat) (h : CorTF F X L U A C Γ) :
    CorTF n (fun q => X (i q)) (fun q => L (i q)) (fun q => U (i q)) A C Γ := by
  constructor
  · intro f g a b c hf hg; exact h.1 (i f) (i g) a b c (hi f hf) (hi g hg)
  · intro f g a b c hf hg; exact h.2 (i f) (i g) a b c (hi f hf) (hi g hg)

private theorem h1_local_corT_eq (F : Nat) (X L L' : Nat → Triangle Rat)
    (U U' : Nat → Fin 3 → Point Rat) (A : Rat × Rat × Rat → Prop) (C Γ : Rat)
    (h : CorTF F X L U A C Γ) (hl : ∀ f, f<F → L f=L' f) (hu : ∀ f, f<F → U f=U' f) :
    CorTF F X L' U' A C Γ := by
  constructor
  · intro f g a b c hf hg ha hb hc row
    exact h.1 f g a b c hf hg ha hb hc (by simpa only [Dval,hl f hf,hl g hg] using row)
  · intro f g a b c hf hg ha hb hc hz row
    exact h.2 f g a b c hf hg ha hb hc (by simpa only [Dval,hl f hf,hl g hg] using hz)
      (by simpa only [D1val,cornerTri,hl f hf,hl g hg,hu f hf,hu g hg] using row)

private theorem h1_triangle_eq (s t : Triangle Rat) (h : ∀ k, corner s k=corner t k) : s=t :=
  triangle_eq_of_hinge_corners s t 0 1 (by decide) (h 0) (h 1) (h _)

noncomputable section
theorem h1_tree_guard_view (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (ho : Con.reference coeffHeight x=some o)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (X q : Nat → Triangle Rat)
    (hq : Fib.RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (ord : Nat → Order) (hord : ExteriorOrderLabels x mask ord)
    (U : Nat → Fin 3 → Point Rat) (C Γ : Rat)
    (hT : CorTF (Labels.recordInput x mask).length X q U (AdmW 4) C Γ)
    (j : Nat) (hj : j<13) (hc : GuardConnected (srcN x) mask j)
    (eps : Rat) (heps : eps=1 ∨ eps= -1) :
    let N := srcN x
    let P := h1RawTriangle (refP o) N
    let Q := fun f => permute (ord f) (q (exteriorTreeFace x mask f))
    let V := exteriorFrameField (P (guardOff j)) (Q (guardOff j)) x mask ord U
    let u := h1GuardUField j V
    let p := fun w => refP o (guardLabel N j w)
    ∃ Y : Nat → Triangle Rat,
      CorTF templateFaces.length Y (fun f => mapTriangle (h1Signed eps) (h1FaceTriangle p f))
         (fun f k => h1Signed eps (u f (HGT.corner (h1FaceAt f) k.val))) (AdmW 4) C Γ ∧
      (OverlapWitness templateFaces.length Y → OverlapWitness (Labels.recordInput x mask).length X) := by
  intro N P Q V u p
  let off := guardOff j
  let s := P off
  let t := Q off
  let idx := fun f => exteriorTreeFace x mask (off+f)
  let sig := fun f => SourceCut.cornerOrder (ord (off+f)) (h1MeshOrder j)
  have perm (f : Nat) := SourceCut.cornerOrder_perm (ord (off+f)) (h1MeshOrder j)
  have hb (f : Nat) (hf : f<templateFaces.length) : off+f<1797 :=
    localGuard_bound j hj _ (h1_local_guard_face j f hj hf)
  have hi (f : Nat) (hf : f<templateFaces.length) := exterior_tree_lt x src hx mask hr _ (hb f hf)
  obtain ⟨hn,hg,hpl⟩ := h1_guard_placement x src hx o ho mask hr q hq ord hord j hj hc
  let Xr := inverseLayout s t X
  let Lr := inverseLayout s t q
  let Ur := pulledField s t U
  let Xp := CP.pX sig (fun f => Xr (idx f))
  let Lp := CP.pX sig (fun f => Lr (idx f))
  let Up := CP.pV sig (fun f => Ur (idx f))
  have hT' := corT_pullback s t hn hg _ X q U (AdmW 4) (fun _ h => h.1) C Γ hT
  have hp := CP.corTF_pt _ _ _ _ _ _ _ (h1_local_corT _ _ idx hi Xr Lr Ur _ _ _ hT')
      sig perm (CP.admW_place 4)
  have hLay (f) (hf : f<templateFaces.length) : Lp f=h1FaceTriangle p f := by
    apply h1_triangle_eq
    intro k
    have hplace := congrArg (fun T => corner T ((h1MeshOrder j).index k)) (hpl (off+f) (h1_local_guard_face j f hj hf))
    change corner (permute (ord (off+f)) (q (idx f))) _ = corner (mapTriangle (normalize s t) (P (off+f))) _ at hplace
    rw [corner_permute,corner_map] at hplace
    change corner (CP.pt (Lr (idx f)) (SourceCut.cornerOrder (ord (off+f)) (h1MeshOrder j))) k=_
    rw [SourceCut.cornerOrder_pt,corner_permute,corner_permute]
    change corner (mapTriangle (inversePoint s t) (q (idx f))) _=_
    rw [corner_map,hplace,inversePoint_normalize s t hn hg,h1_raw_corner,h1_mesh_corner N j f hj hf,
      h1_face_triangle_corner]
  have hField (f) (hf : f<templateFaces.length) : Up f=(fun k : Fin 3 => u f (HGT.corner (h1FaceAt f) k.val)) := by
    funext k
    rw [show u f (HGT.corner (h1FaceAt f) k.val)=V (off+f) ((h1MeshOrder j).index k) from h1_local_corner_value j f hf V k]
    rcases CP.fin3 k with rfl|rfl|rfl <;> rfl
  have hraw := h1_local_corT_eq _ Xp Lp (h1FaceTriangle p) Up _ _ C Γ hp hLay hField
  refine ⟨_,h1_signed_corT eps heps _ _ _ _ _ C Γ hraw,?_⟩
  intro hov
  have h := CP.overlap_pt _ _ sig perm (h1_signed_overlap _ Xp eps heps hov)
  obtain ⟨f,g,z,hf,hg',hne,hf',hg''⟩ := h
  apply h1_inverse_overlap _ X s t hn hg
  refine ⟨idx f,idx g,z,hi f hf,hi g hg',?_,hf',hg''⟩
  intro hij
  exact hne (Nat.add_left_cancel (exterior_tree_injective x src hx mask hr _ _ (hb f hf) (hb g hg') hij))
end
end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_tree_guard_view
