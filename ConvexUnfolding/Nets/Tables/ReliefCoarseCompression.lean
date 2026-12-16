module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseRationalGap
public import ConvexUnfolding.Nets.Tables.ReliefWindingSort

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Combining equal projected winding generators

Merging two equal or opposite columns adds their winding bounds. Every
realized row remains in the resulting range. Sorting the columns merely
changes the order in which the integer checker visits its branches.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.WindingGap

theorem shift_commute (p : Pair) (g h : Generator) (a b : Int) :
    shift (shift p g a) h b=shift (shift p h b) g a := by
  apply Prod.ext <;> dsimp only [shift] <;> omega

theorem Reach.permute {gs hs : List Generator} {p r : Pair}
    (h : Reach gs p r) (hp : gs.Perm hs) : Reach hs p r := by
  induction hp generalizing p with
  | nil => exact h
  | cons g hp ih =>
    cases h with
    | cons k lo hi tail => exact .cons k lo hi (ih tail)
  | swap g h' gs =>
    cases h with
    | cons a al ah hnext =>
      cases hnext with
      | cons b bl bh tail =>
        rw [shift_commute] at tail
        exact .cons b bl bh (.cons a al ah tail)
  | trans h1 h2 ih1 ih2 => exact ih2 (ih1 h)

def mergeBound (g h : Generator) : Generator := {h with bound:=g.bound+h.bound}
def insertColumn (g : Generator) : List Generator → List Generator
  | [] => [g]
  | h::gs =>
    if g.slope=h.slope ∧ g.offset=h.offset then mergeBound g h::gs
    else if g.slope= -h.slope ∧ g.offset= -h.offset then mergeBound g h::gs
    else h::insertColumn g gs

private theorem insert_reaches (g : Generator) (k : Int) (lo : -(g.bound:Int)≤k) (hi : k≤(g.bound:Int))
    (gs : List Generator) (p r : Pair) (hr : Reach gs (shift p g k) r) : Reach (insertColumn g gs) p r := by
  induction gs generalizing p with
  | nil => exact .cons k lo hi hr
  | cons h gs ih =>
    cases hr with
    | cons l ll lh tail =>
      rw [insertColumn]
      split
      · rename_i he
        have eq : shift (shift p g k) h l=shift p (mergeBound g h) (k+l) := by
          apply Prod.ext <;> simp only [shift,mergeBound,he.1,he.2,Int.add_mul] <;> omega
        rw [eq] at tail
        exact .cons (k+l) (by dsimp only [mergeBound]; omega) (by dsimp only [mergeBound]; omega) tail
      · split
        · rename_i he
          have eq : shift (shift p g k) h l=shift p (mergeBound g h) (l-k) := by
            apply Prod.ext <;> simp only [shift,mergeBound,he.1,he.2,Int.sub_mul,Int.mul_neg] <;> omega
          rw [eq] at tail
          exact .cons (l-k) (by dsimp only [mergeBound]; omega) (by dsimp only [mergeBound]; omega) tail
        · rw [shift_commute] at tail
          exact .cons l ll lh (ih _ tail)

def compress : List Generator → List Generator
  | [] => []
  | g::gs => if g.slope=0 ∧ g.offset=0 then compress gs else insertColumn g (compress gs)

theorem Reach.compress {gs : List Generator} {p r : Pair} (h : Reach gs p r) :
    Reach (WindingGap.compress gs) p r := by
  induction h with
  | nil p => exact .nil _
  | @cons g gs p r k lo hi tail ih =>
    rw [WindingGap.compress]
    split
    · rename_i he
      have hp : shift p g k=p := by simp only [shift,he.1,he.2,Int.mul_zero,Int.add_zero]
      rwa [hp] at ih
    · exact insert_reaches g k lo hi _ _ _ ih

def orderedColumns (gs : List Generator) :=
  WindingSort.kernelSort (compress gs) (fun g h => decide (h.slope.natAbs≤g.slope.natAbs))

def compressedCheck (gs : List Generator) (p : Pair) (e : Int) : Bool := check (orderedColumns gs) p e

theorem compressed_check_sound (gs : List Generator) (p r : Pair) (D s T : Nat) (hD : 0<D) (hT : 1≤T)
    (hr : Reach gs p r) (hc : compressedCheck gs p ((D/2^s:Nat):Int)=true) :
    let v := ((r.1:Rat)+(r.2:Rat)/(T:Rat))/(D:Rat)
    let e := SectionC.DyadicBounds.radius s/(T:Rat)
    v< -e ∨ e<v :=
  scaled_check_sound (orderedColumns gs) p r D s T hD hT
    (hr.compress.permute (WindingSort.kernelSort_perm _ _).symm) hc

#print axioms compressed_check_sound
end ConvexUnfolding.SectionK.WindingGap
