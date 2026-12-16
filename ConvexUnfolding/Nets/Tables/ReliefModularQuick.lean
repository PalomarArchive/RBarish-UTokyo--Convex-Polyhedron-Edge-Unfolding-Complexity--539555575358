module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryCacheChecks

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Early termination on a separated modular interval

A terminal transformed record can be paid by the uncompressed slope and
offset ranges immediately. If its envelope intersects the target, the
ordered integer branch check still covers every winding count.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.WindingGap.Modular

def checkEnd (gs : List Generator) (p : Pair) (e : Int) : Bool :=
  match gs with
  | [] => leaf p e
  | _::_ => prune p (radius gs) e || compressedCheck gs p e

def quickVerify : List Hint → List Generator → Pair → Int → Bool
  | [],gs,p,e => checkEnd gs p e
  | (i,n)::hint,gs,p,e =>
    let m := mag ((FastTable.ag gs (i)).getD default).slope
    let cols := gs.map (column n m)
    let q := base n m p
    decide (0<n ∧ 0<m) && fits m cols q (n*e) && quickVerify hint cols q (n*e)

theorem quick_sound (hints : List Hint) (gs : List Generator) (p r : Pair) (e t : Int)
    (he : 0≤e) (ht : 1≤t) (h : Reach gs p r) (pass : quickVerify hints gs p e=true) : separated e (r.1*t+r.2) := by
  induction hints generalizing gs p r e with
  | nil =>
    cases gs with
    | nil => cases h; exact leaf_sound _ _ _ ht pass
    | cons g gs =>
      rcases Bool.or_eq_true_iff.mp pass with ok|ok
      · exact check_sound _ _ _ _ _ ht h (by rw [check]; exact Bool.or_eq_true_iff.mpr (Or.inl ok))
      · exact check_sound _ _ _ _ _ ht (h.compress.permute (WindingSort.kernelSort_perm _ _).symm) ok
  | cons hint hints ih =>
    rcases hint with ⟨i,n⟩
    simp only [quickVerify,Bool.and_eq_true,decide_eq_true_eq] at pass
    have hn : 0<(n:Int) := by exact_mod_cast pass.1.1.1
    exact step_sound hn pass.1.1.2 ht he h pass.1.2
      (fun z hz => ih _ _ z _ (Int.mul_nonneg (Int.le_of_lt hn) he) hz pass.2)

#print axioms quick_sound
end ConvexUnfolding.SectionK.WindingGap.Modular

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionK.WindingGap

def cachedQuickModular (i : Nat) (hints : List Modular.Hint) :=
  let row := RecordCache.entryRow i
  Modular.quickVerify hints row.2.2 row.2.1 ((row.1/2^900:Nat):Int)

theorem cached_quick_gap (i : Nat) (hints : List Modular.Hint) (h : cachedQuickModular i hints=true) : CachedGap i := by
  let row := RecordCache.entryRow i
  intro T hT r hr
  exact Modular.quick_sound hints row.2.2 row.2.1 r ((row.1/2^900:Nat):Int) (T:Int)
    (Int.natCast_nonneg _) (by exact_mod_cast hT) hr h

#print axioms cached_quick_gap
end ConvexUnfolding.SectionK.ReliefPackets.Winding
