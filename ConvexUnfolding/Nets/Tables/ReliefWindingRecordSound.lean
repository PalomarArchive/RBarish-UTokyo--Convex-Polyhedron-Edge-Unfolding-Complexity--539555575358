module

public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefCoarseProjection
public import ConvexUnfolding.Nets.Tables.ReliefCoarseRationalGap

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact denominator and winding semantics of the compiled contact record
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionK.WindingGap
open ConvexUnfolding.SectionC.DyadicBounds

def rationalColumns (D : Nat) (gs : List (Nat × Coeff)) : List Generator :=
  gs.map fun h => let z := iPair D h.2; ⟨z.1,z.2,(FastTable.ag turnBound (h.1)).getD 0⟩

def windingValue (base : Coeff) (gs : List (Nat × Coeff)) (k : Nat → Int) : Coeff :=
  (base.1+(gs.map fun g => (k g.1:Rat)*g.2.1).sum,
   base.2+(gs.map fun g => (k g.1:Rat)*g.2.2).sum)

def recordTurns (gs : List (Nat × Coeff)) (k : Nat → Int) : Prop :=
  ∀ g∈gs, -(((FastTable.ag turnBound (g.1)).getD 0:Nat):Int)≤k g.1 ∧ k g.1≤(((FastTable.ag turnBound (g.1)).getD 0:Nat):Int)

private theorem foldScale (gs : List (Nat × Coeff)) (z : Nat) (hz : 0<z) :
    let D := gs.foldl (fun d g => Nat.lcm d (lcmPair g.2)) z
    0<D ∧ z∣D ∧ ∀ g∈gs, lcmPair g.2∣D := by
  induction gs generalizing z with
  | nil => simp [hz]
  | cons g gs ih =>
    have hg : 0<lcmPair g.2 := Nat.lcm_pos g.2.1.den_pos g.2.2.den_pos
    obtain ⟨hD,hd,hall⟩ := ih _ (Nat.lcm_pos hz hg)
    refine ⟨hD,Nat.dvd_trans (Nat.dvd_lcm_left _ _) hd,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact Nat.dvd_trans (Nat.dvd_lcm_right _ _) hd
    · exact hall _ ht

theorem record_scale_sound (p : Coeff) (gs : List (Nat × Coeff)) :
    0<recordScale p gs ∧ lcmPair p∣recordScale p gs ∧ ∀ g∈gs, lcmPair g.2∣recordScale p gs :=
  foldScale gs (lcmPair p) (Nat.lcm_pos p.1.den_pos p.2.den_pos)

theorem integerize_scaled (D : Nat) (q : Rat) (hd : q.den∣D) :
    (integerize D q:Rat)=q*(D:Rat) := by
  have hn : (q.num:Rat)/(q.den:Rat)=q :=
    (Rat.mkRat_eq_div q.num q.den).symm.trans (Rat.mkRat_self q)
  have hp : (0:Rat)<(q.den:Rat) := by exact_mod_cast q.den_pos
  have hm : ((D/q.den:Nat):Rat)*(q.den:Rat)=(D:Rat) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hq : (q.num:Rat)=q*(q.den:Rat) := by
    have v := congrArg (fun t : Rat => t*(q.den:Rat)) hn
    simpa only [Rat.div_mul_cancel (Rat.ne_of_gt hp)] using v
  simp only [integerize,Rat.intCast_mul,Rat.intCast_natCast]
  rw [hq,← hm]
  grind

private theorem columns_reach (D : Nat) (k : Nat → Int) (gs : List (Nat × Coeff))
    (hb : recordTurns gs k) (hd : ∀ g∈gs, lcmPair g.2∣D) (p : Pair) :
    ∃ r, Reach (rationalColumns D gs) p r ∧
      (r.1:Rat)=(p.1:Rat)+(gs.map fun g => (k g.1:Rat)*g.2.1).sum*(D:Rat) ∧
      (r.2:Rat)=(p.2:Rat)+(gs.map fun g => (k g.1:Rat)*g.2.2).sum*(D:Rat) := by
  induction gs generalizing p with
  | nil => exact ⟨p,.nil p,by simp [Rat.add_zero],by simp [Rat.add_zero]⟩
  | cons g gs ih =>
    let z := iPair D g.2
    let col : Generator := ⟨z.1,z.2,turnBound[g.1]?.getD 0⟩
    have hdiv := hd g (List.mem_cons_self ..)
    have h1 := integerize_scaled D g.2.1 (Nat.dvd_trans (Nat.dvd_lcm_left _ _) hdiv)
    have h2 := integerize_scaled D g.2.2 (Nat.dvd_trans (Nat.dvd_lcm_right _ _) hdiv)
    obtain ⟨r,hr,hr1,hr2⟩ := ih (fun a h => hb a (List.mem_cons_of_mem _ h))
      (fun a h => hd a (List.mem_cons_of_mem _ h)) (shift p col (k g.1))
    have h := hb g (List.mem_cons_self ..)
    refine ⟨r,.cons (k g.1) h.1 h.2 hr,?_,?_⟩
    · simp only [shift,col,z,iPair,Rat.intCast_add,Rat.intCast_mul,h1] at hr1
      simp only [List.map_cons,List.sum_cons]
      rw [hr1]
      grind
    · simp only [shift,col,z,iPair,Rat.intCast_add,Rat.intCast_mul,h2] at hr2
      simp only [List.map_cons,List.sum_cons]
      rw [hr2]
      grind

/-- Raw integer reachability and its exact interpretation in each rational coordinate. -/
theorem record_winding_reach (p : Coeff) (gs : List (Nat × Coeff)) (k : Nat → Int)
    (hb : recordTurns gs k) :
    let D := recordScale p gs
    0<D ∧ ∃ r, Reach (rationalColumns D gs) (iPair D p) r ∧
      (r.1:Rat)/(D:Rat)=(windingValue p gs k).1 ∧ (r.2:Rat)/(D:Rat)=(windingValue p gs k).2 := by
  intro D
  obtain ⟨hD,hp,hg⟩ := record_scale_sound p gs
  have hn : (D:Rat)≠0 := Rat.ne_of_gt (by exact_mod_cast hD)
  obtain ⟨r,hr,e1,e2⟩ := columns_reach D k gs hb hg (iPair D p)
  have h1 := integerize_scaled D p.1 (Nat.dvd_trans (Nat.dvd_lcm_left _ _) hp)
  have h2 := integerize_scaled D p.2 (Nat.dvd_trans (Nat.dvd_lcm_right _ _) hp)
  refine ⟨hD,r,hr,?_,?_⟩
  · have e : (r.1:Rat)=(windingValue p gs k).1*(D:Rat) := by
      simpa only [windingValue,iPair,h1,Rat.add_mul] using e1
    rw [e,Rat.mul_div_cancel hn]
  · have e : (r.2:Rat)=(windingValue p gs k).2*(D:Rat) := by
      simpa only [windingValue,iPair,h2,Rat.add_mul] using e2
    rw [e,Rat.mul_div_cancel hn]

def recordValue (j f c l g d : Nat) (pt dir : Q2) (k : Nat → Int) : Coeff :=
  windingValue (baseProjection j f c l g d pt dir) ((termsOn j l).map fun i => (i,generatorProjection i pt dir)) k

theorem record_value_components (j f c l g d : Nat) (pt dir : Q2) (k : Nat → Int) :
    recordValue j f c l g d pt dir k=
    ((baseProjection j f c l g d pt dir).1+
      ((termsOn j l).map fun i => (k i:Rat)*(generatorProjection i pt dir).1).sum,
     (baseProjection j f c l g d pt dir).2+
      ((termsOn j l).map fun i => (k i:Rat)*(generatorProjection i pt dir).2).sum) := by
  simp only [recordValue,windingValue,List.map_map,Function.comp_def]

theorem numberRecord_reach (j f c l g d : Nat) (pt dir : Q2) (k : Nat → Int)
    (hk : ∀ i∈termsOn j l, -((turnBound[i]?.getD 0:Nat):Int)≤k i ∧ k i≤((turnBound[i]?.getD 0:Nat):Int)) :
    let recd := numberRecord j f c l g d pt dir
    let v := recordValue j f c l g d pt dir k
    0<recd.1 ∧ ∃ r, Reach recd.2.2 recd.2.1 r ∧ (r.1:Rat)/(recd.1:Rat)=v.1 ∧ (r.2:Rat)/(recd.1:Rat)=v.2 := by
  apply record_winding_reach
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  simpa only [FastTable.ag_array] using hk i hi

theorem record_gap_of_raw (j f c l g d : Nat) (pt dir : Q2) (k : Nat → Int) (T : Nat)
    (hk : ∀ i∈termsOn j l, -((turnBound[i]?.getD 0:Nat):Int)≤k i ∧ k i≤((turnBound[i]?.getD 0:Nat):Int))
    (raw : let recd := numberRecord j f c l g d pt dir
      ∀ r, 0<recd.1 → Reach recd.2.2 recd.2.1 r →
      let u := ((r.1:Rat)+(r.2:Rat)/(T:Rat))/(recd.1:Rat)
      let e := SectionC.DyadicBounds.radius 900/(T:Rat)
      u< -e ∨ e<u) :
    let v := recordValue j f c l g d pt dir k
    let e := SectionC.DyadicBounds.radius 900/(T:Rat)
    v.1+v.2/(T:Rat)< -e ∨ e<v.1+v.2/(T:Rat) := by
  intro v e
  let recd := numberRecord j f c l g d pt dir
  obtain ⟨hD,r,hr,h1,h2⟩ := numberRecord_reach j f c l g d pt dir k hk
  have hs := raw r hD hr
  have he : ((r.1:Rat)+(r.2:Rat)/(T:Rat))/(recd.1:Rat)=v.1+v.2/(T:Rat) := by
    change (r.1:Rat)/(recd.1:Rat)=v.1 at h1
    change (r.2:Rat)/(recd.1:Rat)=v.2 at h2
    rw [← h1,← h2]
    simp only [Rat.div_def]
    grind
  change ((r.1:Rat)+(r.2:Rat)/(T:Rat))/(recd.1:Rat)< -e ∨ e<((r.1:Rat)+(r.2:Rat)/(T:Rat))/(recd.1:Rat) at hs
  rwa [he] at hs

theorem numberRecord_gap_of_separated (j f c l g d : Nat) (pt dir : Q2) (k : Nat → Int) (T : Nat) (hT : 1≤T)
    (hk : ∀ i∈termsOn j l, -((turnBound[i]?.getD 0:Nat):Int)≤k i ∧ k i≤((turnBound[i]?.getD 0:Nat):Int))
    (hsep : let recd := numberRecord j f c l g d pt dir
      ∀ r, Reach recd.2.2 recd.2.1 r → separated ((recd.1/2^900:Nat):Int) (r.1*(T:Int)+r.2)) :
    let v := recordValue j f c l g d pt dir k
    let e := SectionC.DyadicBounds.radius 900/(T:Rat)
    v.1+v.2/(T:Rat)< -e ∨ e<v.1+v.2/(T:Rat) :=
  record_gap_of_raw j f c l g d pt dir k T hk
    (fun r hD hr => scaled_point_sound r _ 900 T hD hT (hsep r hr))

/-- The contact record uses the field on the first face minus that on the second face. -/
theorem passes_record_gap (j f c l g d : Nat) (pt dir : Q2) (k : Nat → Int) (T : Nat) (hT : 1≤T)
    (hk : ∀ i∈termsOn j l, -((turnBound[i]?.getD 0:Nat):Int)≤k i ∧ k i≤((turnBound[i]?.getD 0:Nat):Int))
    (hc : passes j f c l g d pt dir=true) :
    let v := recordValue j f c l g d pt dir k
    let e := SectionC.DyadicBounds.radius 900/(T:Rat)
    v.1+v.2/(T:Rat)< -e ∨ e<v.1+v.2/(T:Rat) :=
  record_gap_of_raw j f c l g d pt dir k T hk
    (fun r hD hr => compressed_check_sound _ _ r _ 900 T hD hT hr hc)

end ConvexUnfolding.SectionK.ReliefPackets.Winding

#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.numberRecord_reach
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.numberRecord_gap_of_separated
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.passes_record_gap
