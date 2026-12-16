module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseIntegerGap

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Integer affine separation over a signed coordinate box

Each coordinate has integer lower and upper bounds. A fixed coordinate
requires one recursive call, and an empty coordinate interval has no
admissible coefficient vector.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.WindingGap.Lattice

structure RangeColumn where
  lo : Int
  hi : Int
  slope : Int
  offset : Int
deriving Inhabited, Repr, DecidableEq

def boxValue : List RangeColumn → (Nat → Int) → Pair
  | [], _ => (0,0)
  | c::cs, z =>
    let tail := boxValue cs (fun i => z (i+1))
    (z 0*c.slope+tail.1,z 0*c.offset+tail.2)

def rangeCheck (p : Pair) (e : Int) : List RangeColumn → Bool
  | [] => leaf p e
  | c::cs =>
    let recAt := fun (k : Int) => rangeCheck (p.1+k*c.slope,p.2+k*c.offset) e cs
    if c.hi<c.lo then true else
    if c.lo=c.hi then recAt c.lo else
    if c.slope=0 ∧ c.offset=0 then rangeCheck p e cs else
    (List.range (c.hi-c.lo+1).toNat).all (fun i => recAt (c.lo+(i:Int)))

theorem range_check_sound (p : Pair) (e : Int) (cs : List RangeColumn) (z : Nat → Int)
    (t : Int) (ht : 1≤t)
    (bounds : ∀ i, i<cs.length →
      (cs[i]?.getD default).lo≤z i ∧ z i≤(cs[i]?.getD default).hi)
    (pass : rangeCheck p e cs=true) :
    separated e ((p.1+(boxValue cs z).1)*t+(p.2+(boxValue cs z).2)) := by
  induction cs generalizing p z with
  | nil => simpa only [boxValue,Int.add_zero] using leaf_sound p e t ht pass
  | cons c cs ih =>
    have head : c.lo≤z 0 ∧ z 0≤c.hi := by simpa using bounds 0 (by simp)
    have tail (i : Nat) (hi : i<cs.length) :
        (cs[i]?.getD default).lo≤z (i+1) ∧ z (i+1)≤(cs[i]?.getD default).hi := by
      simpa using bounds (i+1) (by simpa using hi)
    have hstep : rangeCheck (p.1+z 0*c.slope,p.2+z 0*c.offset) e cs=true := by
      unfold rangeCheck at pass
      split at pass
      · omega
      · split at pass
        · rename_i he
          rwa [show z 0=c.lo by omega]
        · split at pass
          · rename_i hz
            simpa only [hz.1,hz.2,Int.mul_zero,Int.add_zero] using pass
          · let j := (z 0-c.lo).toNat
            have hj : j<(c.hi-c.lo+1).toNat := by dsimp [j]; omega
            have eqv : c.lo+(j:Int)=z 0 := by dsimp [j]; omega
            simpa only [eqv] using List.all_eq_true.mp pass j (List.mem_range.mpr hj)
    simpa only [boxValue,Int.add_assoc] using ih _ (fun i => z (i+1)) tail hstep

#print axioms range_check_sound
end ConvexUnfolding.SectionK.WindingGap.Lattice
