module
public import Init

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A structurally recursive merge sort for closed integer certificates
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.WindingSort

def merge (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs++ys
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | n+1, x::xs, y::ys =>
    if le x y then x::merge le n xs (y::ys) else y::merge le n (x::xs) ys

theorem merge_perm (le : α → α → Bool) (n : Nat) (xs ys : List α) :
    (merge le n xs ys).Perm (xs++ys) := by
  induction n generalizing xs ys with
  | zero => exact .refl _
  | succ n ih =>
    cases xs with
    | nil => exact .refl _
    | cons x xs =>
      cases ys with
      | nil => rw [merge,List.append_nil]
      | cons y ys =>
        rw [merge]
        split
        · exact .cons _ (ih _ _)
        · exact ((ih (x::xs) ys).cons y).trans List.perm_middle.symm

def round (le : α → α → Bool) : List (List α) → List (List α)
  | a::b::xs => merge le (a.length+b.length) a b::round le xs
  | xs => xs

theorem round_perm (le : α → α → Bool) (xs : List (List α)) : (round le xs).flatten.Perm xs.flatten := by
  induction xs using round.induct with
  | case1 a b xs ih =>
    exact ((merge_perm le _ a b).append ih).trans (by rw [List.append_assoc]; rfl)
  | case2 xs h => rw [round.eq_2 le xs h]

def finish (le : α → α → Bool) : Nat → List (List α) → List α
  | 0, xs => xs.flatten
  | _+1, [] => []
  | _+1, [a] => a
  | n+1, a::b::xs => finish le n (round le (a::b::xs))

theorem finish_perm (le : α → α → Bool) (n : Nat) (xs : List (List α)) :
    (finish le n xs).Perm xs.flatten := by
  induction n generalizing xs with
  | zero => exact .refl _
  | succ n ih =>
    cases xs with
    | nil => exact .refl _
    | cons a xs =>
      cases xs with
      | nil => simp only [finish,List.flatten_cons,List.flatten_nil,List.append_nil]; rfl
      | cons b xs => exact (ih _).trans (round_perm le _)

def kernelSort (xs : List α) (le : α → α → Bool) : List α := finish le 32 (xs.map fun x => [x])

theorem kernelSort_perm (xs : List α) (le : α → α → Bool) : (kernelSort xs le).Perm xs := by
  have e : (xs.map fun x => [x]).flatten=xs := by induction xs <;> simp [*]
  have h := finish_perm le 32 (xs.map fun x => [x])
  rw [e] at h; exact h

#print axioms kernelSort_perm
end ConvexUnfolding.SectionK.WindingSort
