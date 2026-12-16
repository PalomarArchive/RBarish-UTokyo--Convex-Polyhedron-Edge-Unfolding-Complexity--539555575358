module
public import Complexity.TapeEquiv
public import Complexity.Classes

/-! Restore an arbitrary simulated output word to a clean one-tape input. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained
open Complexity

/-- Scan to the three closing separators, erase them, and return to the first bit. -/
def unpack : Machine where
  states := 6
  start := 0
  code := fun q a => match q.val, a with
    | 0, .bit b => .step (.bit b) .right 0
    | 0, .sep => .step .blank .right 1
    | 1, .sep => .step .blank .right 2
    | 2, .sep => .step .blank .left 3
    | 3, .blank => .step .blank .left 4
    | 4, .blank => .step .blank .left 5
    | 5, .bit b => .step (.bit b) .left 5
    | 5, .sep => .step .blank .right 6
    | 6, _ => .halt true
    | _, _ => .halt false

private theorem back_run (p : Word) (r : List Symbol) :
    run unpack (p.length+2) ⟨5, (⟨p.map .bit ++ [.sep,.blank],r⟩ : Tape).move .left⟩ =
      some (true,⟨[.blank,.blank],p.reverse.map .bit ++ r⟩) := by
  induction p generalizing r with
  | nil => rfl
  | cons b bs ih =>
    change run unpack (bs.length+2)
      ⟨5,(⟨bs.map .bit ++ [.sep,.blank],Symbol.bit b :: r⟩ : Tape).move .left⟩ = _
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append] using ih (Symbol.bit b :: r)

private theorem forward_run (p w : Word) :
    run unpack (w.length + p.length + w.length + 7)
      ⟨0, ⟨p.map .bit ++ [.sep,.blank], w.map .bit ++ [.sep,.sep,.sep]⟩⟩ =
      some (true, ⟨[.blank,.blank],(p.reverse ++ w).map .bit ++ [.blank,.blank,.blank]⟩) := by
  induction w generalizing p with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Nat.add_zero, List.append_nil]
    exact back_run p [.blank,.blank,.blank]
  | cons b bs ih =>
    have bound : (b::bs).length + p.length + (b::bs).length + 7 =
        (bs.length + (b::p).length + bs.length + 7) + 1 := by simp; omega
    rw [bound]
    change run unpack _ ⟨0, ⟨(b::p).map .bit ++ [.sep,.blank], bs.map .bit ++ [.sep,.sep,.sep]⟩⟩ = _
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ih (b::p)

/-- The prepared tape agrees symbol-for-symbol with a clean copy of the input. -/
theorem unpack_run (w : Word) : ∃ t u, t ≤ 2*w.length+10 ∧
    run unpack t ⟨unpack.start, ⟨[.sep,.blank],w.map .bit ++ [.sep,.sep,.sep]⟩⟩ = some (true,u) ∧
    (Tape.ofInput w).Equivalent u ∧ u.right ≠ [] := by
  refine ⟨w.length+0+w.length+7, ⟨[.blank,.blank],w.map Symbol.bit ++ [Symbol.blank,Symbol.blank,Symbol.blank]⟩,
    by omega, forward_run [] w, ?_, ?_⟩
  · exact ((Tape.ofInput w).pad_equivalent 2 3).symm
  · simp

#print axioms unpack_run
end ConvexUnfolding.FineGrained
