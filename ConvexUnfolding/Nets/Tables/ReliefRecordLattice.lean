module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefRecordCache

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact integer projections on a common velocity lattice
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionK.WindingGap
open ConvexUnfolding.SectionC.DyadicBounds

abbrev ZVelocity := Pair × Pair

def readPair (D : Nat) (p : Pair) : Coeff := ((p.1:Rat)/(D:Rat),(p.2:Rat)/(D:Rat))
def readVelocity (D : Nat) (u : ZVelocity) : Velocity := (readPair D u.1,readPair D u.2)
def minusPair (u v : Pair) : Pair := (u.1-v.1,u.2-v.2)
def minusZ (u v : ZVelocity) : ZVelocity := (minusPair u.1 v.1,minusPair u.2 v.2)
def projectZ (d : Pair) (u : ZVelocity) : Pair :=
  (d.1*u.2.1-d.2*u.1.1,d.1*u.2.2-d.2*u.1.2)
def columnsZ (ids : List Nat) (g : Nat → Pair) : List Generator :=
  ids.map fun i => ⟨(g i).1,(g i).2,(FastTable.ag turnBound (i)).getD 0⟩

theorem projectZ_correct (H G : Nat) (axis : Pair) (u : ZVelocity) :
    project (readPair H axis) (readVelocity G u)=readPair (H*G) (projectZ axis u) := by
  apply Prod.ext <;> simp only [readPair,readVelocity,project,projectZ,scale2,sub2,
    Rat.intCast_sub,Rat.intCast_mul,Rat.natCast_mul,Rat.div_def,Rat.inv_mul_rev] <;> grind

theorem minusZ_correct (G : Nat) (u v : ZVelocity) :
    minus (readVelocity G u) (readVelocity G v)=readVelocity G (minusZ u v) := by
  apply Prod.ext <;> apply Prod.ext <;> simp only [minusZ,minusPair,minus,sub2,readVelocity,readPair,
    Rat.intCast_sub,Rat.div_def] <;> grind

private theorem int_reach (ids : List Nat) (g : Nat → Pair) (k : Nat → Int)
    (hk : ∀ i∈ids, -((turnBound[i]?.getD 0:Nat):Int)≤k i ∧ k i≤((turnBound[i]?.getD 0:Nat):Int))
    (D : Nat) (p : Pair) : ∃ r, Reach (columnsZ ids g) p r ∧
      (readPair D r).1=(readPair D p).1+(ids.map fun i => (k i:Rat)*(readPair D (g i)).1).sum ∧
      (readPair D r).2=(readPair D p).2+(ids.map fun i => (k i:Rat)*(readPair D (g i)).2).sum := by
  induction ids generalizing p with
  | nil => exact ⟨p,.nil p,by simp [Rat.add_zero],by simp [Rat.add_zero]⟩
  | cons i ids ih =>
    let z : Generator := ⟨(g i).1,(g i).2,(FastTable.ag turnBound i).getD 0⟩
    obtain ⟨r,hr,h1,h2⟩ := ih (fun j hj => hk j (List.mem_cons_of_mem _ hj)) (shift p z (k i))
    have hi := hk i (List.mem_cons_self ..)
    refine ⟨r,.cons (k i) (by simpa only [FastTable.ag_array] using hi.1)
      (by simpa only [FastTable.ag_array] using hi.2) hr,?_,?_⟩
    · rw [h1]; simp only [z,shift,readPair,Rat.intCast_add,Rat.intCast_mul,Rat.div_def,List.map_cons,List.sum_cons]; grind
    · rw [h2]; simp only [z,shift,readPair,Rat.intCast_add,Rat.intCast_mul,Rat.div_def,List.map_cons,List.sum_cons]; grind

theorem lattice_gap (i H G : Nat) (axis : Pair) (u v : ZVelocity) (t : Nat → ZVelocity)
    (hH : 0<H) (hG : 0<G)
    (hpt : pointOf (entryA i)=pointOf (entryB i))
    (hax : contactDirection (entryE i)=readPair H axis)
    (ha : face (entryA i) (entryC i)=readVelocity G u)
    (hb : face (entryB i) 0=readVelocity G v)
    (hgen : ∀ n∈termsOn (sheetOf (entryA i)) (sheetOf (entryB i)),
      turn (pointOf (entryA i)) n=readVelocity G (t n))
    (sep : ∀ T : Nat, 1≤T → ∀ r, Reach
      (columnsZ (termsOn (sheetOf (entryA i)) (sheetOf (entryB i))) (fun n => projectZ axis (t n)))
      (projectZ axis (minusZ u v)) r → separated (((H*G)/2^900:Nat):Int) (r.1*(T:Int)+r.2)) : EntryGap i := by
  intro k T hT hk
  let ids := termsOn (sheetOf (entryA i)) (sheetOf (entryB i))
  let D := H*G
  let p := projectZ axis (minusZ u v)
  let g := fun n => projectZ axis (t n)
  obtain ⟨r,hr,h1,h2⟩ := int_reach ids g k hk D p
  have h := scaled_point_sound r D 900 T (Nat.mul_pos hH hG) hT (sep T hT r hr)
  have ebase := base (entryA i) (entryB i) (entryC i) (contactDirection (entryE i)) hpt
  rw [ha,hb,hax,minusZ_correct,projectZ_correct] at ebase
  rw [← hax] at ebase
  have eqgen (n : Nat) (hn : n∈ids) : generatorProjection n (pointOf (entryA i)) (contactDirection (entryE i))=readPair D (g n) := by
    rw [gen,hax,hgen n hn,projectZ_correct]
  have ev : contactRecordValue (entryA i) (entryB i) (entryE i) (entryC i) k=readPair D r := by
    unfold contactRecordValue
    rw [record_value_components,ebase]
    apply Prod.ext
    · rw [h1]; apply congrArg (fun x : Rat => (readPair D p).1+x)
      apply congrArg List.sum; apply List.map_congr_left; intro n hn; rw [eqgen n hn]
    · rw [h2]; apply congrArg (fun x : Rat => (readPair D p).2+x)
      apply congrArg List.sum; apply List.map_congr_left; intro n hn; rw [eqgen n hn]
  dsimp only
  rw [ev]
  have q : ((r.1:Rat)+(r.2:Rat)/(T:Rat))/(D:Rat)=(readPair D r).1+(readPair D r).2/(T:Rat) := by
    simp only [readPair,Rat.div_def]; grind
  rwa [q] at h

end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache.lattice_gap
