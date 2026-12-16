module
public import ConvexUnfolding.Nets.Tables.ReliefLatticeBox

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Integer separation using cached suffix ranges for the slope and the value at one
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.WindingGap.Lattice

structure Limits where
  loSlope : Int
  hiSlope : Int
  loOne : Int
  hiOne : Int

def columnLimits (c : RangeColumn) (v : Int) : Pair :=
  if 0≤v then (c.lo*v,c.hi*v) else (c.hi*v,c.lo*v)

def extend (c : RangeColumn) (b : Limits) : Limits :=
  let x := columnLimits c c.slope
  let y := columnLimits c (c.slope+c.offset)
  ⟨x.1+b.loSlope,x.2+b.hiSlope,y.1+b.loOne,y.2+b.hiOne⟩

def prepare : List RangeColumn → Limits × List (RangeColumn × Limits)
  | [] => (⟨0,0,0,0⟩,[])
  | c::cs =>
    let suffix := prepare cs
    let b := extend c suffix.1
    (b,(c,b)::suffix.2)

def insideLimit (p : Pair) (b : Limits) (e : Int) :=
  decide ((0≤p.1+b.loSlope ∧ e<p.1+p.2+b.loOne) ∨
    (p.1+b.hiSlope≤0 ∧ p.1+p.2+b.hiOne< -e))

def runFast (p : Pair) (e : Int) : List (RangeColumn × Limits) → Bool
  | [] => leaf p e
  | (c,b)::cs =>
    if insideLimit p b e then true else
    let recAt := fun (k : Int) => runFast (p.1+k*c.slope,p.2+k*c.offset) e cs
    if c.hi<c.lo then true else
    if c.lo=c.hi then recAt c.lo else
    if c.slope=0 ∧ c.offset=0 then runFast p e cs else
    (List.range (c.hi-c.lo+1).toNat).all (fun i => recAt (c.lo+(i:Int)))

def rangeStepCheck (p : Pair) (e : Int) (cs : List RangeColumn) := runFast p e (prepare cs).2

private theorem interval_sound (c : RangeColumn) (k v : Int) (hl : c.lo≤k) (hh : k≤c.hi) :
    (columnLimits c v).1≤k*v ∧ k*v≤(columnLimits c v).2 := by
  unfold columnLimits
  split
  · rename_i hv
    exact ⟨Int.mul_le_mul_of_nonneg_right hl hv,Int.mul_le_mul_of_nonneg_right hh hv⟩
  · rename_i hv
    have h : v≤0 := by omega
    exact ⟨Int.mul_le_mul_of_nonpos_right hh h,Int.mul_le_mul_of_nonpos_right hl h⟩

private theorem limits_sound (cs : List RangeColumn) (z : Nat → Int)
    (bounds : ∀ i, i<cs.length → (cs[i]?.getD default).lo≤z i ∧ z i≤(cs[i]?.getD default).hi) :
    (prepare cs).1.loSlope≤(boxValue cs z).1 ∧ (boxValue cs z).1≤(prepare cs).1.hiSlope ∧
    (prepare cs).1.loOne≤(boxValue cs z).1+(boxValue cs z).2 ∧
    (boxValue cs z).1+(boxValue cs z).2≤(prepare cs).1.hiOne := by
  induction cs generalizing z with
  | nil => simp [prepare,boxValue]
  | cons c cs ih =>
    have head : c.lo≤z 0 ∧ z 0≤c.hi := by simpa using bounds 0 (by simp)
    have rest := ih (fun i => z (i+1)) (fun i hi => by simpa using bounds (i+1) (by simpa using hi))
    have x := interval_sound c (z 0) c.slope head.1 head.2
    have y := interval_sound c (z 0) (c.slope+c.offset) head.1 head.2
    dsimp only [prepare,boxValue,extend]
    rw [Int.mul_add] at y
    omega

private theorem limit_separates (p : Pair) (e : Int) (cs : List RangeColumn) (z : Nat → Int)
    (t : Int) (ht : 1≤t)
    (bounds : ∀ i, i<cs.length → (cs[i]?.getD default).lo≤z i ∧ z i≤(cs[i]?.getD default).hi)
    (pass : insideLimit p (prepare cs).1 e=true) :
    separated e ((p.1+(boxValue cs z).1)*t+(p.2+(boxValue cs z).2)) := by
  have ⟨la,ha,lb,hb⟩ := limits_sound cs z bounds
  rcases of_decide_eq_true pass with h|h
  · have h0 : 0≤p.1+(boxValue cs z).1 := by omega
    have m := Int.mul_le_mul_of_nonneg_left ht h0
    simp only [Int.mul_one] at m
    exact Or.inr (by omega)
  · have h0 : p.1+(boxValue cs z).1≤0 := by omega
    have m := Int.mul_le_mul_of_nonpos_left h0 ht
    simp only [Int.mul_one] at m
    exact Or.inl (by omega)

private theorem range_step_sound (p : Pair) (e : Int) (cs : List RangeColumn) (z : Nat → Int)
    (t : Int) (ht : 1≤t)
    (bounds : ∀ i, i<cs.length →
      (cs[i]?.getD default).lo≤z i ∧ z i≤(cs[i]?.getD default).hi)
    (pass : rangeStepCheck p e cs=true) :
    separated e ((p.1+(boxValue cs z).1)*t+(p.2+(boxValue cs z).2)) := by
  induction cs generalizing p z with
  | nil => simpa only [boxValue,Int.add_zero] using leaf_sound p e t ht pass
  | cons c cs ih =>
    have head : c.lo≤z 0 ∧ z 0≤c.hi := by simpa using bounds 0 (by simp)
    have tail (i : Nat) (hi : i<cs.length) :
        (cs[i]?.getD default).lo≤z (i+1) ∧ z (i+1)≤(cs[i]?.getD default).hi := by
      simpa using bounds (i+1) (by simpa using hi)
    by_cases fast : insideLimit p (prepare (c::cs)).1 e=true
    · exact limit_separates p e _ z t ht bounds fast
    · have hstep : rangeStepCheck (p.1+z 0*c.slope,p.2+z 0*c.offset) e cs=true := by
        change ¬insideLimit p (extend c (prepare cs).1) e=true at fast
        simp only [rangeStepCheck,prepare,runFast,fast,Bool.false_eq_true,ite_false] at pass
        split at pass
        · omega
        · split at pass
          · rwa [show z 0=c.lo by omega]
          · split at pass
            · rename_i hz
              simpa only [rangeStepCheck,hz.1,hz.2,Int.mul_zero,Int.add_zero] using pass
            · let j := (z 0-c.lo).toNat
              have hj : j<(c.hi-c.lo+1).toNat := by dsimp [j]; omega
              have eqv : c.lo+(j:Int)=z 0 := by dsimp [j]; omega
              simpa only [rangeStepCheck,eqv] using List.all_eq_true.mp pass j (List.mem_range.mpr hj)
      simpa only [boxValue,Int.add_assoc] using ih _ (fun i => z (i+1)) tail hstep

/-- An empty coordinate can discharge the entire box before any other coordinate is enumerated. -/
def fastRangeCheck (p : Pair) (e : Int) (cs : List RangeColumn) :=
  cs.any (fun c => decide (c.hi<c.lo)) || rangeStepCheck p e cs

theorem fast_range_sound (p : Pair) (e : Int) (cs : List RangeColumn) (z : Nat → Int)
    (t : Int) (ht : 1≤t)
    (bounds : ∀ i, i<cs.length →
      (cs[i]?.getD default).lo≤z i ∧ z i≤(cs[i]?.getD default).hi)
    (pass : fastRangeCheck p e cs=true) :
    separated e ((p.1+(boxValue cs z).1)*t+(p.2+(boxValue cs z).2)) := by
  rcases Bool.or_eq_true_iff.mp pass with h|h
  · obtain ⟨c,hc,empty⟩ := List.any_eq_true.mp h
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    have hh : cs[i].lo≤z i ∧ z i≤cs[i].hi := by simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using bounds i hi
    have := of_decide_eq_true empty
    omega
  · exact range_step_sound _ _ _ _ _ ht bounds h

end ConvexUnfolding.SectionK.WindingGap.Lattice
#print axioms ConvexUnfolding.SectionK.WindingGap.Lattice.fast_range_sound
