module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefResidueDistance

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Reuse of the same projected generator band across contact base points
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionK.WindingGap RecordCache

def bandKey (i : Nat) :=
  (angleId (slotE i),facePoint (slotA i),entryIds i)

def distanceFacts (i pivot n : Nat) : Pair :=
  let gs := (entryRow i).2.2
  let m := mag ((FastTable.ag gs (pivot)).getD default).slope
  (m,Modular.band (n:Int) m gs)

theorem distance_facts_same (i j pivot n : Nat) (eqv : bandKey i=bandKey j) :
    distanceFacts i pivot n=distanceFacts j pivot n := by
  simp only [bandKey,Prod.mk.injEq] at eqv
  obtain ⟨ha,hp,hs⟩ := eqv
  unfold distanceFacts entryRow angleZ entryTurn entryTurnSlot
  rw [ha,hp,hs]

def checkBaseDistance (i n : Nat) (b : Pair) : Bool :=
  let row := entryRow i
  let p := row.2.1
  let e := ((row.1/2^900:Nat):Int)
  let a := mag (Modular.rem (n*p.1) b.1)
  let w := b.2+mag (n*p.2)+n*e
  decide (0<(n:Int) ∧ 0<b.1 ∧ w<a ∧ a+w<b.1)

theorem cached_gap_of_distance_facts (i pivot n : Nat) (b : Pair)
    (hb : distanceFacts i pivot n=b) (ok : checkBaseDistance i n b=true) : CachedGap i := by
  apply cached_distance_gap i pivot n
  change checkBaseDistance i n (distanceFacts i pivot n)=true
  rwa [hb]

end ConvexUnfolding.SectionK.ReliefPackets.Winding
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.cached_gap_of_distance_facts
