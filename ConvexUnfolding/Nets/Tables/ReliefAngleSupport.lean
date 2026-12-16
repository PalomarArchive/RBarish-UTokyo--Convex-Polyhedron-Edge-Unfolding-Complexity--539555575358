module
public import ConvexUnfolding.Nets.Tables.ReliefContactAngles
public import ConvexUnfolding.Nets.Tables.ReliefContactEntries

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Inclusive triangle support from the ranks and signs of two incident edge directions
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionI.Ext

def previousRay (v : Nat) := 3*(v/3)+(cornerOf v+2)%3
def angleLE (ang : Nat → Nat) (pos : Nat → Bool) (i j : Nat) : Bool :=
  if pos i=pos j then decide (ang j≤ang i) else decide (ang i≤ang j)
def fastSideLE (ang : Nat → Nat) (pos : Nat → Bool) (v e : Nat) :=
  angleLE ang pos v e && angleLE ang pos e (previousRay v)
def fastSideGE (ang : Nat → Nat) (pos : Nat → Bool) (v e : Nat) :=
  angleLE ang pos e v && angleLE ang pos (previousRay v) e
def fastSupported (ang : Nat → Nat) (pos : Nat → Bool) (a b e : Nat) :=
  (fastSideLE ang pos a e && fastSideGE ang pos b e) || (fastSideLE ang pos b e && fastSideGE ang pos a e)
def fastCaseSupported (a b : Nat) (first : Bool) (k : Nat) :=
  fastSupported angleOf forwardPositive a b (carrier a b first k)
def edgeRay (v : Nat) := edgeDirection v (cornerOf v)

def EdgeAngle (ang : Nat → Nat) (pos : Nat → Bool) (frame : Nat → Q2) (n v : Nat) : Prop :=
  ang v≤n ∧ ∃ s : Rat, edgeRay v=scale2 s (frame (ang v)) ∧ (if pos v then 0<s else s<0)

private theorem ray_reverse (u v : Q2) : det2 u v= -(det2 v u) := by unfold det2; grind

private theorem ray_scale (s t : Rat) (u v : Q2) :
    det2 (scale2 s u) (scale2 t v)=(s*t)*det2 u v := by simp only [det2,scale2]; grind

private theorem previous_vector (v : Nat) : edgeRay (previousRay v)=
    sub2 (trianglePoint v ((cornerOf v+2)%3)) (pointOf v) := by
  have bd : (previousRay v)/3=v/3 := by unfold previousRay; omega
  have cm : cornerOf (previousRay v)=(cornerOf v+2)%3 := by simp only [previousRay,cornerOf]; omega
  have nx : ((cornerOf v+2)%3+1)%3=cornerOf v := by unfold cornerOf; omega
  simp only [edgeRay,edgeDirection,cm,nx,trianglePoint,sheetOf,faceOf,bd,pointOf]

private theorem signed_product (s t : Rat) (p q : Bool) (hs : if p then 0<s else s<0)
    (ht : if q then 0<t else t<0) : if p=q then 0<s*t else s*t<0 := by
  cases p <;> cases q <;> simp_all only [Bool.false_eq_true,ite_false,ite_true,Bool.true_eq_false]
  · have h := Rat.mul_pos (show 0< -s by grind) (show 0< -t by grind)
    simpa only [Rat.neg_mul,Rat.mul_neg,Rat.neg_neg] using h
  · have h := Rat.mul_pos (show 0< -s by grind) ht
    rw [Rat.neg_mul] at h
    grind
  · have h := Rat.mul_pos hs (show 0< -t by grind)
    rw [Rat.mul_neg] at h
    grind
  · exact Rat.mul_pos hs ht

theorem angleLE_iff (ang : Nat → Nat) (pos : Nat → Bool) (frame : Nat → Q2) (n i j : Nat)
    (order : ∀ u v, u≤n → v≤n → (0<det2 (frame u) (frame v) ↔ u<v))
    (hi : EdgeAngle ang pos frame n i) (hj : EdgeAngle ang pos frame n j) :
    angleLE ang pos i j=true ↔ det2 (edgeRay i) (edgeRay j)≤0 := by
  obtain ⟨bi,s,ei,si⟩ := hi
  obtain ⟨bj,t,ej,tj⟩ := hj
  have hp := signed_product s t (pos i) (pos j) si tj
  let d := det2 (frame (ang i)) (frame (ang j))
  have ord : 0<d ↔ ang i<ang j := order _ _ bi bj
  have rev : d<0 ↔ ang j<ang i := by
    have h := order _ _ bj bi
    rw [ray_reverse (frame (ang j)) (frame (ang i))] at h
    change 0< -d ↔ ang j<ang i at h
    grind
  rw [ei,ej,ray_scale]
  change angleLE ang pos i j=true ↔ s*t*d≤0
  by_cases h : pos i=pos j
  · simp only [angleLE,h,ite_true,decide_eq_true_eq] at hp ⊢
    have m := Rat.mul_pos_iff_of_pos_left (b:=d) hp
    grind
  · simp only [angleLE,h,ite_false,decide_eq_true_eq] at hp ⊢
    have m := Rat.mul_pos_iff_of_pos_left (b:=-d) (show 0< -(s*t) by grind)
    rw [Rat.neg_mul,Rat.mul_neg,Rat.neg_neg] at m
    grind

private theorem at_vertex_sides (v : Nat) (dir : Q2) :
    (sideLE v (pointOf v) dir=true ↔ 0≤det2 dir (edgeRay v) ∧ det2 dir (edgeRay (previousRay v))≤0) ∧
    (sideGE v (pointOf v) dir=true ↔ det2 dir (edgeRay v)≤0 ∧ 0≤det2 dir (edgeRay (previousRay v))) := by
  let c := cornerOf v
  let d := fun k => det2 dir (sub2 (trianglePoint v k) (pointOf v))
  have hc : c<3 := Nat.mod_lt _ (by decide)
  have h0 : d c=0 := by dsimp only [d,c,pointOf,trianglePoint,det2,sub2]; grind
  have h1 : d ((c+1)%3)= -(det2 dir (edgeRay v)) := by
    dsimp only [d,c,pointOf,trianglePoint,edgeRay,edgeDirection,det2,sub2]
    grind
  have h2 : d ((c+2)%3)=det2 dir (edgeRay (previousRay v)) := congrArg (det2 dir) (previous_vector v).symm
  have all (p : Nat → Prop) [DecidablePred p] :
      (List.range 3).all (fun k => decide (p k))=true ↔ p c ∧ p ((c+1)%3) ∧ p ((c+2)%3) := by
    constructor
    · intro h
      have q (i : Nat) (hi : i<3) : p i := of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_range.mpr hi))
      exact ⟨q c hc,q _ (Nat.mod_lt _ (by decide)),q _ (Nat.mod_lt _ (by decide))⟩
    · rintro ⟨ha,hb,hc'⟩
      apply List.all_eq_true.mpr
      intro i hi
      have hlt := List.mem_range.mp hi
      apply decide_eq_true
      rcases (show i=c ∨ i=(c+1)%3 ∨ i=(c+2)%3 by omega) with rfl|rfl|rfl <;> assumption
  constructor
  · change ((List.range 3).all (fun k => decide (d k≤0))=true) ↔ _
    rw [all,h0,h1,h2]
    grind
  · change ((List.range 3).all (fun k => decide (0≤d k))=true) ↔ _
    rw [all,h0,h1,h2]
    grind

private theorem fast_sides_iff (ang : Nat → Nat) (pos : Nat → Bool) (frame : Nat → Q2) (n v e : Nat)
    (order : ∀ u w, u≤n → w≤n → (0<det2 (frame u) (frame w) ↔ u<w))
    (he : EdgeAngle ang pos frame n e) (hv : EdgeAngle ang pos frame n v)
    (hp : EdgeAngle ang pos frame n (previousRay v)) :
    (fastSideLE ang pos v e=true ↔ sideLE v (pointOf v) (edgeRay e)=true) ∧
    (fastSideGE ang pos v e=true ↔ sideGE v (pointOf v) (edgeRay e)=true) := by
  have s := at_vertex_sides v (edgeRay e)
  have a := angleLE_iff ang pos frame n e v order he hv
  have b := angleLE_iff ang pos frame n v e order hv he
  have c := angleLE_iff ang pos frame n e (previousRay v) order he hp
  have d := angleLE_iff ang pos frame n (previousRay v) e order hp he
  rw [ray_reverse (edgeRay v) (edgeRay e)] at b
  rw [ray_reverse (edgeRay (previousRay v)) (edgeRay e)] at d
  simp only [fastSideLE,fastSideGE,Bool.and_eq_true,a,b,c,d,s.1,s.2]
  grind

theorem fastSupported_iff (ang : Nat → Nat) (pos : Nat → Bool) (frame : Nat → Q2) (n a b e : Nat)
    (order : ∀ i j, i≤n → j≤n → (0<det2 (frame i) (frame j) ↔ i<j))
    (he : EdgeAngle ang pos frame n e) (ha : EdgeAngle ang pos frame n a)
    (hA : EdgeAngle ang pos frame n (previousRay a)) (hb : EdgeAngle ang pos frame n b)
    (hB : EdgeAngle ang pos frame n (previousRay b)) (hpt : pointOf a=pointOf b) :
    fastSupported ang pos a b e=true ↔ supportsAt a b (pointOf a) (edgeRay e)=true := by
  have aS := fast_sides_iff ang pos frame n a e order he ha hA
  have bS := fast_sides_iff ang pos frame n b e order he hb hB
  rw [← hpt] at bS
  simp only [fastSupported,supportsAt,Bool.or_eq_true,Bool.and_eq_true,aS.1,aS.2,bS.1,bS.2]

theorem carrier_raw_ray (a b : Nat) (first : Bool) (k : Nat) (hk : k<3) :
    edgeRay (carrier a b first k)=caseAxis a b first k := by
  let v := if first then a else b
  have hd : (carrier a b first k)/3=v/3 := by unfold carrier; change (3*(v/3)+k)/3=v/3; omega
  have hm : cornerOf (carrier a b first k)=k := by unfold cornerOf carrier; omega
  simp only [edgeRay,caseAxis,hm,edgeDirection,trianglePoint,sheetOf,faceOf,hd,v]

theorem fastCaseSupported_iff (a b : Nat) (first : Bool) (k : Nat) (hk : k<3)
    (order : ∀ i j, i≤lastAngle → j≤lastAngle → (0<det2 (angleFrame i) (angleFrame j) ↔ i<j))
    (he : EdgeAngle angleOf forwardPositive angleFrame lastAngle (carrier a b first k))
    (ha : EdgeAngle angleOf forwardPositive angleFrame lastAngle a)
    (hA : EdgeAngle angleOf forwardPositive angleFrame lastAngle (previousRay a))
    (hb : EdgeAngle angleOf forwardPositive angleFrame lastAngle b)
    (hB : EdgeAngle angleOf forwardPositive angleFrame lastAngle (previousRay b)) (hpt : pointOf a=pointOf b) :
    fastCaseSupported a b first k=true ↔ supportsAt a b (pointOf a) (caseAxis a b first k)=true := by
  rw [← carrier_raw_ray a b first k hk]
  exact fastSupported_iff _ _ _ lastAngle a b _ order he ha hA hb hB hpt

end ConvexUnfolding.SectionK.ReliefPackets.Winding

#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.fastCaseSupported_iff
