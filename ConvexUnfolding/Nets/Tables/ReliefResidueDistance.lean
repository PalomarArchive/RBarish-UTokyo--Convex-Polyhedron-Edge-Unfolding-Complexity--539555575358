module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryCacheChecks

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Separation by the distance from a single multiple to its nearest winding residue
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.WindingGap.Modular

def band (n m : Int) : List Generator → Int
  | [] => 0
  | g::gs => (g.bound:Int)*(mag (rem (n*g.slope) m)+mag (n*g.offset))+band n m gs

private theorem band_radius (n m : Int) (gs : List Generator) :
    band n m gs=(radius (gs.map (column n m))).1+(radius (gs.map (column n m))).2 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [band,List.map_cons,radius,column,Int.mul_add,ih]
    omega

def distancePass (pivot : Nat) (n : Int) (gs : List Generator) (p : Pair) (e : Int) : Bool :=
  let m := mag ((FastTable.ag gs (pivot)).getD default).slope
  let a := mag (rem (n*p.1) m)
  let w := band n m gs+mag (n*p.2)+n*e
  decide (0<n ∧ 0<m ∧ w<a ∧ a+w<m)

theorem distance_sound (pivot : Nat) (n : Int) (gs : List Generator) (p r : Pair) (e t : Int)
    (he : 0≤e) (ht : 1≤t) (h : Reach gs p r) (ok : distancePass pivot n gs p e=true) :
    separated e (r.1*t+r.2) := by
  let m := mag (gs[pivot]?.getD default).slope
  let q := base n m p
  let box := radius (gs.map (column n m))
  have ⟨hn,hm,away,inside⟩ := of_decide_eq_true ok
  change band n m gs+mag q.2+n*e<mag q.1 at away
  change mag q.1+(band n m gs+mag q.2+n*e)<m at inside
  rw [band_radius] at away inside
  change box.1+box.2+mag q.2+n*e<mag q.1 at away
  change mag q.1+(box.1+box.2+mag q.2+n*e)<m at inside
  apply step_sound hn hm ht he h
  · apply decide_eq_true
    change mag q.1+box.1+mag q.2+box.2+n*e<m
    omega
  · intro z hz
    have bnd := reach_bounds hz
    change q.1-box.1≤z.1 ∧ z.1≤q.1+box.1 ∧ q.2-box.2≤z.2 ∧ z.2≤q.2+box.2 at bnd
    have off := Lattice.mag_limits q.2
    have err := Int.mul_nonneg (Int.le_of_lt hn) he
    by_cases neg : q.1<0
    · rw [show mag q.1= -q.1 by simp [mag,neg]] at away
      have hz0 : z.1≤0 := by omega
      have bound := Int.mul_le_mul_of_nonpos_left hz0 ht
      simp only [Int.mul_one] at bound
      exact Or.inl (by omega)
    · rw [show mag q.1=q.1 by simp [mag,neg]] at away
      have hz0 : 0≤z.1 := by omega
      have bound := Int.mul_le_mul_of_nonneg_left ht hz0
      simp only [Int.mul_one] at bound
      exact Or.inr (by omega)

end ConvexUnfolding.SectionK.WindingGap.Modular

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionK.WindingGap

def cachedDistance (i pivot n : Nat) : Bool :=
  let row := RecordCache.entryRow i
  Modular.distancePass pivot (n:Int) row.2.2 row.2.1 ((row.1/2^900:Nat):Int)

theorem cached_distance_gap (i pivot n : Nat) (h : cachedDistance i pivot n=true) : CachedGap i := by
  let row := RecordCache.entryRow i
  intro T hT r hr
  exact Modular.distance_sound pivot (n:Int) row.2.2 row.2.1 r _ (T:Int)
    (Int.natCast_nonneg _) (by exact_mod_cast hT) hr h

end ConvexUnfolding.SectionK.ReliefPackets.Winding
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.cached_distance_gap
