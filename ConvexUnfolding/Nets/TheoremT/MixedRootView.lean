module
public import ConvexUnfolding.Nets.Unfoldings.SourceCutCorners
public import ConvexUnfolding.Nets.Unfoldings.RowPullback
public import ConvexUnfolding.Nets.Unfoldings.GraphRigidity
public import ConvexUnfolding.Nets.Fibers.FwdB2
public import ConvexUnfolding.Nets.Strong.StrongRestrict

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

All faces in the common reference frame and their literal corner orders.
The finite physical disk, the reference disk, and the field all undergo
the same transformations. Interior disjointness is equivalent before and
after these transformations.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskPermutation
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ.Development

def literalBody (s t : Triangle Rat) (id : Nat → Nat) (ord : Nat → Order) (Y : Nat → Triangle Rat)
    (f : Nat) : Triangle Rat := permute (ord f) (mapTriangle (inversePoint s t) (Y (id f)))

def literalField (s t : Triangle Rat) (id : Nat → Nat) (ord : Nat → Order)
    (U : Nat → Fin 3 → Point Rat) (f : Nat) (k : Fin 3) := pullVector s t (U (id f) ((ord f).index k))

theorem literal_body_corner (s t : Triangle Rat) (id : Nat → Nat) (ord : Nat → Order)
    (Y : Nat → Triangle Rat) (f : Nat) (k : Fin 3) :
    corner (literalBody s t id ord Y f) k=inversePoint s t (corner (Y (id f)) ((ord f).index k)) := by
  rw [literalBody,corner_permute,corner_map]

theorem pull_injective (s t : Triangle Rat) (hs : Nondegenerate s) (hg : RootGram s t)
    (x y : Point Rat) (h : inversePoint s t x=inversePoint s t y) : x=y := by
  have h' := congrArg (fun v => sub v (inversePoint s t y)) h
  rw [inversePoint_difference,inversePoint_difference] at h'
  have hm := pullVector_dot s t hs hg (sub x y) (sub x y)
  rw [h'] at hm
  apply (sub_zero_iff x y).mp
  apply (sq_zero_iff _).mp
  change dot (sub x y) (sub x y)=0
  rw [←hm]
  unfold pullVector sub dot
  grind


theorem literal_closed (s t : Triangle Rat) (hs : Nondegenerate s) (hg : RootGram s t)
    (id : Nat → Nat) (ord : Nat → Order) (Y : Nat → Triangle Rat) (f : Nat) (p : Point Rat) :
    Closed (Y (id f)) p ↔ Closed (literalBody s t id ord Y f) (inversePoint s t p) := by
  have lin : PreservesCombinations (inversePoint s t) := fun q a b c h => (carry_inversePoint s t q (a,b,c) h).symm
  rw [literalBody,SectionI.Strong.Restrict.closed_permute,SectionI.Strong.ClosedContact.closed_map _ lin]
  constructor
  · intro hp; exact ⟨p,hp,rfl⟩
  · rintro ⟨q,hq,eq⟩
    exact (pull_injective s t hs hg q p eq) ▸ hq

theorem literal_disjoint (s t : Triangle Rat) (hs : Nondegenerate s) (hg : RootGram s t)
    (id : Nat → Nat) (ord : Nat → Order) (Y : Nat → Triangle Rat) (f g : Nat) :
    InteriorsDisjoint (Y (id f)) (Y (id g)) ↔
      InteriorsDisjoint (literalBody s t id ord Y f) (literalBody s t id ord Y g) := by
  have lin : PreservesCombinations (inversePoint s t) := fun q a b c h => (carry_inversePoint s t q (a,b,c) h).symm
  have eq (i : Nat) (z : Point Rat) :
      Interior (literalBody s t id ord Y i) z ↔ ∃ p, Interior (Y (id i)) p ∧ inversePoint s t p=z := by
    rw [literalBody,interior_permute,interior_map _ lin]
  constructor
  · rintro d z ⟨a,b⟩
    obtain ⟨p,hp,ep⟩ := (eq f z).mp a
    obtain ⟨q,hq,eq'⟩ := (eq g z).mp b
    exact d p ⟨hp,(pull_injective s t hs hg p q (ep.trans eq'.symm)).symm ▸ hq⟩
  · rintro d p ⟨a,b⟩
    exact d (inversePoint s t p) ⟨(eq f _).mpr ⟨p,a,rfl⟩,(eq g _).mpr ⟨p,b,rfl⟩⟩

theorem literal_corT (s t : Triangle Rat) (hs : Nondegenerate s) (hg : RootGram s t)
    (m n : Nat) (id : Nat → Nat) (hi : ∀ f, f<n → id f<m) (ord : Nat → Order)
    (Y q A : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (C Γ : Rat)
    (hcor : CorTF m Y q U (AdmW 4) C Γ)
    (hp : ∀ f, f<n → ∀ k : Fin 3, corner (q (id f)) ((ord f).index k)=normalize s t (corner (A f) k)) :
    CorTF n (literalBody s t id ord Y) A (literalField s t id ord U) (AdmW 4) C Γ := by
  let sig := fun f => SourceCut.cornerOrder (ord f) .abc
  have perm (f : Nat) := SourceCut.cornerOrder_perm (ord f) .abc
  let Xr := inverseLayout s t Y
  let Lr := inverseLayout s t q
  let Ur := pulledField s t U
  have cor0 := corT_pullback s t hs hg m Y q U (AdmW 4) (fun _ h => h.1) C Γ hcor
  have cor1 : CorTF n (fun f => Xr (id f)) (fun f => Lr (id f)) (fun f => Ur (id f)) (AdmW 4) C Γ := by
    constructor
    · intro f g a b c hf h; exact cor0.1 (id f) (id g) a b c (hi f hf) (hi g h)
    · intro f g a b c hf h; exact cor0.2 (id f) (id g) a b c (hi f hf) (hi g h)
  have cor := CP.corTF_pt _ _ _ _ _ _ _ cor1 sig perm (CP.admW_place 4)
  have view (w : Nat → Triangle Rat) (f : Nat) :
      CP.pX sig (fun k => inverseLayout s t w (id k)) f=literalBody s t id ord w f := by
    simp only [CP.pX,sig,SourceCut.cornerOrder_pt,permute_abc]; rfl
  have val (f : Nat) (hf : f<n) : literalBody s t id ord q f=A f := by
    have h (k : Fin 3) : corner (literalBody s t id ord q f) k=corner (A f) k := by
      rw [literal_body_corner,hp f hf k,inversePoint_normalize s t hs hg]
    exact triangle_eq_of_hinge_corners _ _ 0 1 (by decide) (h 0) (h 1) (h _)
  have uval (f : Nat) : CP.pV sig (fun k => Ur (id k)) f=literalField s t id ord U f := by
    funext k
    rcases CP.fin3 k with rfl|rfl|rfl <;> rfl
  constructor
  · intro f g a b c hf h ha hb hc row
    simpa only [Dval,Xr,view] using (cor.1 f g a b c hf h ha hb hc
      (by simpa only [Dval,Lr,view,val f hf,val g h] using row))
  · intro f g a b c hf h ha hb hc hz row
    simpa only [Dval,Xr,view] using (cor.2 f g a b c hf h ha hb hc
      (by simpa only [Dval,Lr,view,val f hf,val g h] using hz)
      (by simpa only [D1val,Lr,view,cornerTri,uval,val f hf,val g h] using row))

#print axioms literal_corT
#print axioms literal_disjoint
end ConvexUnfolding.SectionK.MixedFaces
