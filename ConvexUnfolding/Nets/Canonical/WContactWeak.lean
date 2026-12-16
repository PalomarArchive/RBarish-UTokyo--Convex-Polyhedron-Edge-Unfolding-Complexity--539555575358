module

public import ConvexUnfolding.Nets.Strong.LemmaP

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Closed checker contacts imply weak separation on a valid tree

The third corner of the later record stays at that record under every
climb. Its mark against an earlier record is false. On a nondegenerate
triangle the marked hull omitting this corner contains no interior point.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.DeterministicTreeChecker
open ConvexUnfolding.SectionI.Strong.ClosedContact ConvexUnfolding.SectionI.Strong.StrongTreeChecker
open ConvexUnfolding.SectionI.Strong.LemmaP

theorem w_third_unmarked (I : Input) (hv : InputValid I) (f g : Nat) (hf : f<I.length) (hg : g<f) :
    glueMask I f g 2=false := by
  have ht (m : Nat) : climb I m (f,2)=(f,2) := by
    induction m with
    | zero => rfl
    | succ _ ih => simpa only [climb,climbStep,or_true,ite_true] using ih
  have hne (k : Nat) : top I f 2≠top I g k := by
    intro e
    have he := congrArg Prod.fst e
    change (climb I I.length (f,2)).1=_ at he
    rw [ht] at he
    have hu := top_face_le I hv g k (by omega)
    omega
  change ((decide (top I f 2=top I g 0)) || decide (top I f 2=top I g 1) || decide (top I f 2=top I g 2))=false
  simp only [hne,decide_false,Bool.false_or]

theorem w_marked_edge_no_interior (s t : Triangle Rat) (M : Fin 3 → Bool) (hm : M 2=false)
    (hn : Nondegenerate s) (hc : ContactGlued s t M) (p : Point Rat) :
    ¬(Interior s p ∧ Interior t p) := by
  rintro ⟨h0,h1⟩
  obtain ⟨α,β,γ,hα,hβ,hγ,hsum,he⟩ := h0
  have hs : Closed s p := ⟨α,β,γ,Rat.le_of_lt hα,Rat.le_of_lt hβ,Rat.le_of_lt hγ,hsum,he⟩
  obtain ⟨a,b,c,_,_,_,habc,he',hzero⟩ := hc p hs (interior_closed t p h1)
  have he0 : oppOrient s 2 p=γ*orient s.a s.b s.c := by rw [he]; exact oppOrient_combination s 2 α β γ hsum
  have he1 : oppOrient s 2 p=c*orient s.a s.b s.c := by rw [he']; exact oppOrient_combination s 2 a b c habc
  have hz : c=0 := hzero 2 hm
  rw [hz,Rat.zero_mul] at he1
  exact hn ((Rat.mul_eq_zero.mp (he0.symm.trans he1)).resolve_left (Rat.ne_of_gt hγ))

theorem w_weak_of_ordered_contacts (I : Input) (hv : InputValid I) (X : Nat → Triangle Rat)
    (hne : ∀ f, f<I.length → Nondegenerate (X f))
    (h : ∀ f g, f<I.length → g<f → ContactGlued (X f) (X g) (glueMask I f g))
    (a b : Nat) (ha : a<I.length) (hb : b<I.length) (hab : a≠b) (p : Point Rat) :
    ¬(Interior (X a) p ∧ Interior (X b) p) := by
  by_cases hi : b<a
  · exact w_marked_edge_no_interior _ _ _ (w_third_unmarked I hv a b ha hi) (hne a ha) (h a b ha hi) p
  · have hi' : a<b := by omega
    exact fun he => w_marked_edge_no_interior _ _ _ (w_third_unmarked I hv b a hb hi') (hne b hb) (h b a hb hi') p he.symm

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_weak_of_ordered_contacts
