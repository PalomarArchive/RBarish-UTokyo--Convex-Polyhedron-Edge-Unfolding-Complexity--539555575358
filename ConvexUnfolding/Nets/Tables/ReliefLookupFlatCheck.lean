module

public import ConvexUnfolding.Nets.Tables.ReliefLookupTrees
public import ConvexUnfolding.Nets.Tables.ReliefLookupTrees2
public import ConvexUnfolding.Nets.Tables.ReliefContactPagedData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The literal trees of the four geometry word tables agree with their arrays

Each tree of `ReliefLookupTrees` / `ReliefLookupTrees2` that holds a geometry word table is
compared with `FastTable.ofList` of the array in one kernel evaluation. `geometryWordCheckF`
is a twin of `geometryWordCheck` that reads the flat words from these trees instead of indexing
the array literals.
-/

@[expose] public section

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
open ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 1000000 in
theorem dirT_eq : dirT = FastTable.ofList directionCodes.toList := by decide +kernel

set_option maxRecDepth 1000000 in
theorem angT_eq : angT = FastTable.ofList angleWords.toList := by decide +kernel

set_option maxRecDepth 1000000 in
theorem cornT_eq : cornT = FastTable.ofList vertexCorners.toList := by decide +kernel

set_option maxRecDepth 1000000 in
theorem startT_eq : startT = FastTable.ofList vertexStart.toList := by decide +kernel

theorem get_flat (T : FastTable.Tree Nat) (a : Array Nat) (h : T = FastTable.ofList a.toList)
    (j : Nat) : FastTable.get 0 T j = (FastTable.ag a j).getD 0 := by
  rw [h, FastTable.get_ofList, FastTable.ag_array, FastTable.getD_eq, Array.getElem?_toList]

/-- Word `w` of geometry table `t`, read from the trees. -/
def flatF (t w : Nat) : Nat :=
  if t=0 then FastTable.get 0 dirT w else if t=1 then FastTable.get 0 angT w
  else if t=2 then FastTable.get 0 cornT w else if t=3 then FastTable.get 0 startT w else 0

theorem flatF_eq (t w : Nat) : flatF t w = (flatWords t)[w]?.getD 0 := by
  match t with
  | 0 => simp only [flatF, flatWords, get_flat _ _ dirT_eq, FastTable.ag_array, if_pos]
  | 1 => simp only [flatF, flatWords, get_flat _ _ angT_eq, FastTable.ag_array]; rfl
  | 2 => simp only [flatF, flatWords, get_flat _ _ cornT_eq, FastTable.ag_array]; rfl
  | 3 => simp only [flatF, flatWords, get_flat _ _ startT_eq, FastTable.ag_array]; rfl
  | n+4 => simp only [flatF, flatWords]; simp

def geometryWordCheckF (w : Nat) := (List.range 4).all fun t =>
  decide (wordCount t≤w) || cellWord t w==flatF t w

theorem geometryWordCheckF_eq : geometryWordCheckF = geometryWordCheck := by
  funext w; simp only [geometryWordCheckF, geometryWordCheck, flatF_eq]

end ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
