module
public import ConvexUnfolding.Nets.Tables.H1SignedFrame
public import ConvexUnfolding.Nets.Fibers.FwdTri

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

A supporting side in either common orientation. Two faces with
disjoint interiors admit a supporting cyclic edge in that orientation,
and one strictly separated corner is enough to exclude interior contact.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.MaskPermutation ConvexUnfolding.AffineNormalization ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionJ.Registered

def nextK (i : Fin 3) : Fin 3 := ⟨(i.val+1)%3,Nat.mod_lt _ (by decide)⟩

def Supports (chi : Rat) (A B : Triangle Rat) (i : Fin 3) : Prop :=
  ∀ k : Fin 3, chi*orient (corner A i) (corner A (nextK i)) (corner B k)≤0

private theorem enumerate_support (A B : Triangle Rat)
    (h : ExteriorCorners A.a A.b B ∨ ExteriorCorners A.b A.c B ∨ ExteriorCorners A.c A.a B) :
    ∃ i, ∀ k : Fin 3, orient (corner A i) (corner A (nextK i)) (corner B k)≤0 := by
  rcases h with h|h|h
  · refine ⟨0,?_⟩
    intro k; rcases CP.fin3 k with rfl|rfl|rfl <;> first | exact h.1 | exact h.2.1 | exact h.2.2
  · refine ⟨1,?_⟩
    intro k; rcases CP.fin3 k with rfl|rfl|rfl <;> first | exact h.1 | exact h.2.1 | exact h.2.2
  · refine ⟨2,?_⟩
    intro k; rcases CP.fin3 k with rfl|rfl|rfl <;> first | exact h.1 | exact h.2.1 | exact h.2.2

theorem actual_support_side (A B : Triangle Rat) (chi : Rat) (hchi : chi=1 ∨ chi= -1)
    (hA : 0<chi*orient A.a A.b A.c) (hB : 0<chi*orient B.a B.b B.c)
    (hD : InteriorsDisjoint A B) :
    (∃ i, Supports chi A B i) ∨ ∃ i, Supports chi B A i := by
  let Y := mapTriangle (h1Signed chi)
  have lin : PreservesCombinations (h1Signed chi) := fun q a b c _ => (h1_signed_carry chi q (a,b,c)).symm
  have inj (x y : Point Rat) (e : h1Signed chi x=h1Signed chi y) : x=y := by
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    apply Prod.ext
    · exact a
    · change chi*x.2=chi*y.2 at b
      rcases hchi with h|h <;> rw [h] at b <;> grind
  have hd : InteriorsDisjoint (Y A) (Y B) := by
    rintro z ⟨qa,qb⟩
    obtain ⟨a,ha,ea⟩ := (interior_map _ lin _ _).mp qa
    obtain ⟨b,hb,eb⟩ := (interior_map _ lin _ _).mp qb
    exact hD a ⟨ha,(inj a b (ea.trans eb.symm)).symm ▸ hb⟩
  have pos (T : Triangle Rat) (h : 0<chi*orient T.a T.b T.c) : Counterclockwise (Y T) := by
    change 0<orient (h1Signed chi T.a) (h1Signed chi T.b) (h1Signed chi T.c)
    rw [h1_signed_orient]; exact h
  have tr (S T : Triangle Rat) (h : ExteriorCorners (Y S).a (Y S).b (Y T) ∨
      ExteriorCorners (Y S).b (Y S).c (Y T) ∨ ExteriorCorners (Y S).c (Y S).a (Y T)) :
      ∃ i, Supports chi S T i := by
    obtain ⟨i,hi⟩ := enumerate_support _ _ h
    exact ⟨i,fun k => by simpa only [Y,corner_map,h1_signed_orient] using hi k⟩
  rcases (FwdT.interiorsDisjoint_iff_edgeSeparated _ _ (pos A hA) (pos B hB)).mp hd with h|h|h|h
  · exact Or.inl (tr A B (Or.inl h))
  · exact Or.inl (tr A B (Or.inr (Or.inl h)))
  · exact Or.inl (tr A B (Or.inr (Or.inr h)))
  · exact Or.inr (tr B A h)

theorem one_strict_separates (S E : Triangle Rat) (u v : Point Rat) (sg : Rat)
    (hS : ∀ k : Fin 3, 0≤sg*orient u v (corner S k))
    (hStrict : ∃ k : Fin 3, 0<sg*orient u v (corner S k))
    (hE : ∀ k : Fin 3, sg*orient u v (corner E k)≤0) : InteriorsDisjoint S E := by
  rintro p ⟨⟨a,b,c,ha,hb,hc,hs,hp⟩,⟨d,e,f,hd,he,hf,ht,hq⟩⟩
  have lhs : 0<sg*orient u v p := by
    rw [hp,orient_combination _ _ _ _ _ _ hs]
    have ap := Rat.mul_nonneg (Rat.le_of_lt ha) (hS 0)
    have bp := Rat.mul_nonneg (Rat.le_of_lt hb) (hS 1)
    have cp := Rat.mul_nonneg (Rat.le_of_lt hc) (hS 2)
    obtain ⟨k,hk⟩ := hStrict
    change 0≤a*(sg*orient u v S.a) at ap
    change 0≤b*(sg*orient u v S.b) at bp
    change 0≤c*(sg*orient u v S.c) at cp
    rcases CP.fin3 k with rfl|rfl|rfl
    · have z := Rat.mul_pos ha hk; change 0<a*(sg*orient u v S.a) at z; grind only
    · have z := Rat.mul_pos hb hk; change 0<b*(sg*orient u v S.b) at z; grind only
    · have z := Rat.mul_pos hc hk; change 0<c*(sg*orient u v S.c) at z; grind only
  have rhs : sg*orient u v p≤0 := by
    rw [hq,orient_combination _ _ _ _ _ _ ht]
    have ap := Rat.mul_le_mul_of_nonneg_left (hE 0) (Rat.le_of_lt hd)
    have bp := Rat.mul_le_mul_of_nonneg_left (hE 1) (Rat.le_of_lt he)
    have cp := Rat.mul_le_mul_of_nonneg_left (hE 2) (Rat.le_of_lt hf)
    change d*(sg*orient u v E.a)≤d*0 at ap
    change e*(sg*orient u v E.b)≤e*0 at bp
    change f*(sg*orient u v E.c)≤f*0 at cp
    grind only
  grind only

theorem signed_cyclic_inside (A : Triangle Rat) (chi : Rat) (hA : 0<chi*orient A.a A.b A.c)
    (i k : Fin 3) : 0≤chi*orient (corner A i) (corner A (nextK i)) (corner A k) := by
  rcases CP.fin3 i with rfl|rfl|rfl <;> rcases CP.fin3 k with rfl|rfl|rfl <;>
    unfold nextK corner orient at * <;> simp <;> grind only

#print axioms actual_support_side
#print axioms one_strict_separates
end ConvexUnfolding.SectionK.MixedFaces
