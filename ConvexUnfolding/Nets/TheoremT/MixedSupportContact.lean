module
public import ConvexUnfolding.Nets.TheoremT.MixedSignedSupport

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

A closed contact across a supporting line consists of the sole weak
source corner. If this corner has a strict source-cut increment, even
that contact disappears. A retained interval identifies the contact
with its marked boundary root.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI.Fib

private theorem weighted_nonpos (a b c u v w : Rat) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hu : u≤0) (hv : v≤0) (hw : w≤0) : a*u+b*v+c*w≤0 := by
  have p := Rat.mul_le_mul_of_nonneg_left hu ha
  have q := Rat.mul_le_mul_of_nonneg_left hv hb
  have r := Rat.mul_le_mul_of_nonneg_left hw hc
  grind only

private theorem root_only (a b c u v w : Rat) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hu : 0≤u) (hv : 0<v) (hw : 0<w) (sum : a+b+c=1) (h : a*u+b*v+c*w≤0) :
    a=1 ∧ b=0 ∧ c=0 ∧ u=0 := by
  have au := Rat.mul_nonneg ha hu
  have bv := Rat.mul_nonneg hb (Rat.le_of_lt hv)
  have cw := Rat.mul_nonneg hc (Rat.le_of_lt hw)
  have be : b=0 := (Rat.mul_eq_zero.mp (by grind only : b*v=0)).resolve_right (Rat.ne_of_gt hv)
  have ce : c=0 := (Rat.mul_eq_zero.mp (by grind only : c*w=0)).resolve_right (Rat.ne_of_gt hw)
  have ae : a=1 := by grind only
  subst a; subst b; subst c
  exact ⟨rfl,rfl,rfl,by grind only⟩

theorem support_contact (S E : Triangle Rat) (u v : Point Rat) (sg : Rat) (r : Fin 3)
    (hr : 0≤sg*orient u v (corner S r))
    (hs : ∀ k : Fin 3, k≠r → 0<sg*orient u v (corner S k))
    (he : ∀ k : Fin 3, sg*orient u v (corner E k)≤0) :
    ∀ p, Closed S p → Closed E p → p=corner S r ∧ sg*orient u v (corner S r)=0 := by
  rintro p ⟨a,b,c,ha,hb,hc,sm,ps⟩ ⟨d,e,f,hd,he',hf,tm,pe⟩
  let z := fun i : Fin 3 => sg*orient u v (corner S i)
  have nonpos : sg*orient u v p≤0 := by
    have zv := weighted_nonpos d e f _ _ _ hd he' hf (he 0) (he 1) (he 2)
    change d*(sg*orient u v E.a)+e*(sg*orient u v E.b)+f*(sg*orient u v E.c)≤0 at zv
    rw [pe,orient_combination _ _ _ _ _ _ tm]
    grind only
  have small : a*z 0+b*z 1+c*z 2≤0 := by
    rw [ps,orient_combination _ _ _ _ _ _ sm] at nonpos
    change a*(sg*orient u v S.a)+b*(sg*orient u v S.b)+c*(sg*orient u v S.c)≤0
    grind only
  have val (i : Fin 3) (hi : i≠r) : 0<z i := hs i hi
  rcases CP.fin3 r with rfl|rfl|rfl
  · obtain ⟨rfl,rfl,rfl,h⟩ := root_only a b c _ _ _ ha hb hc hr (val 1 (by decide)) (val 2 (by decide)) sm small
    refine ⟨?_,h⟩; change p=S.a; simpa only [combination,Rat.one_mul,Rat.zero_mul,Rat.add_zero] using ps
  · obtain ⟨rfl,rfl,rfl,h⟩ := root_only b a c (z 1) (z 0) (z 2) hb ha hc hr (val 0 (by decide)) (val 2 (by decide))
      (by grind only) (by grind only)
    refine ⟨?_,h⟩; change p=S.b; simpa only [combination,Rat.one_mul,Rat.zero_mul,Rat.zero_add,Rat.add_zero] using ps
  · obtain ⟨rfl,rfl,rfl,h⟩ := root_only c b a (z 2) (z 1) (z 0) hc hb ha hr (val 1 (by decide)) (val 0 (by decide))
      (by grind only) (by grind only)
    refine ⟨?_,h⟩; change p=S.c; simpa only [combination,Rat.one_mul,Rat.zero_mul,Rat.zero_add,Rat.add_zero] using ps

def RootContact (S E : Triangle Rat) (mark : Point Rat) (K : Prop) : Prop :=
  InteriorsDisjoint S E ∧ ∀ p, Closed S p → Closed E p → K ∧ p=mark

theorem paid_support (S E : Triangle Rat) (u v : Point Rat) (sg : Rat)
    (r : Fin 3) (mark : Point Rat) (K : Prop)
    (hs : ∀ k : Fin 3, k≠r → 0<sg*orient u v (corner S k))
    (hr : 0<sg*orient u v (corner S r) ∨ (K ∧ corner S r=mark ∧ 0≤sg*orient u v (corner S r)))
    (he : ∀ k : Fin 3, sg*orient u v (corner E k)≤0) : RootContact S E mark K := by
  have weak : 0≤sg*orient u v (corner S r) := hr.elim Rat.le_of_lt (fun h => h.2.2)
  have all (k : Fin 3) : 0≤sg*orient u v (corner S k) := by
    by_cases h : k=r
    · exact h ▸ weak
    · exact Rat.le_of_lt (hs k h)
  have other : ∃ k : Fin 3, k≠r := by rcases CP.fin3 r with rfl|rfl|rfl <;> first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩
  obtain ⟨k,hk⟩ := other
  refine ⟨one_strict_separates S E u v sg all ⟨k,hs k hk⟩ he,?_⟩
  intro p hp hq
  obtain ⟨ep,ez⟩ := support_contact S E u v sg r weak hs he p hp hq
  rcases hr with h|⟨keep,eq,_⟩
  · grind only
  · exact ⟨keep,ep.trans eq⟩

theorem extend_cap_contact (B E S : Triangle Rat) (r : Fin 3) (mark : Point Rat) (K : Prop)
    (hB : Counterclockwise B) (hE : Counterclockwise E) (hD : InteriorsDisjoint B E)
    (test : ∀ (o : Bool) (i : Fin 3), let A := if o then E else B
      let Q := if o then B else E
      let sg : Rat := if o then -1 else 1
      Supports 1 A Q i →
      (∀ k : Fin 3, k≠r → 0<sg*orient (corner A i) (corner A (nextK i)) (corner S k)) ∧
        (0<sg*orient (corner A i) (corner A (nextK i)) (corner S r) ∨
          (K ∧ corner S r=mark ∧ 0≤sg*orient (corner A i) (corner A (nextK i)) (corner S r)))) :
    RootContact S E mark K := by
  rcases actual_support_side B E 1 (Or.inl rfl) (by simpa only [Rat.one_mul,Counterclockwise] using hB)
      (by simpa only [Rat.one_mul,Counterclockwise] using hE) hD with ⟨i,hi⟩|⟨i,hi⟩
  · obtain ⟨strict,row⟩ := test false i hi
    exact paid_support S E _ _ 1 r mark K strict row hi
  · obtain ⟨strict,row⟩ := test true i hi
    apply paid_support S E _ _ (-1) r mark K strict row
    intro k
    have good := signed_cyclic_inside E 1 (by simpa only [Rat.one_mul,Counterclockwise] using hE) i k
    grind only

#print axioms extend_cap_contact
end ConvexUnfolding.SectionK.MixedFaces
