module
public import ConvexUnfolding.Nets.Tables.ReliefWindingLinear
public import ConvexUnfolding.Nets.Tables.ReliefEntrySolver

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Reuse of the two projected velocity components across contact directions
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionK.WindingGap

namespace RecordCache

abbrev Velocity := Coeff × Coeff

def vector (h : Nat → Q2) : Velocity := (projected (fun b => (h b).1),projected (fun b => (h b).2))
def minus (u v : Velocity) : Velocity := (sub2 u.1 v.1,sub2 u.2 v.2)
def project (d : Q2) (u : Velocity) : Coeff := sub2 (scale2 d.1 u.2) (scale2 d.2 u.1)
def face (a c : Nat) : Velocity := vector (fun b => atPoint (sheetOf a) (faceOf a) c b (pointOf a))
def turn (p : Q2) (i : Nat) : Velocity := vector (fun b =>
  let v := generator i b
  HGT.killing v.1 v.2 p)

theorem projected_sub (u v : Nat → Rat) :
    projected (fun b => u b-v b)=sub2 (projected u) (projected v) := by
  have he := projected_congr (fun b => u b-v b) (fun b => u b+ -v b) (fun _ _ => by grind)
  rw [he,projected_add,projected_neg]
  apply Prod.ext <;> dsimp [add2,sub2,scale2] <;> grind

theorem vector_sub (u v : Nat → Q2) :
    vector (fun b => sub2 (u b) (v b))=minus (vector u) (vector v) := by
  unfold vector minus sub2
  rw [projected_sub,projected_sub]
  rfl

theorem project_vector (d : Q2) (h : Nat → Q2) :
    projected (fun b => det2 d (h b))=project d (vector h) := by
  unfold det2 project vector
  rw [projected_sub,projected_scale,projected_scale]

theorem base (a b c : Nat) (d : Q2) (h : pointOf a=pointOf b) :
    baseProjection (sheetOf a) (faceOf a) c (sheetOf b) (faceOf b) 0 (pointOf a) d=
      project d (minus (face a c) (face b 0)) := by
  unfold baseProjection
  rw [project_vector,vector_sub]
  unfold face
  rw [h]

theorem gen (pt d : Q2) (i : Nat) :
    generatorProjection i pt d=project d (turn pt i) := project_vector _ _

def row (ids : List Nat) (axis : Q2) (a b : Velocity) (ts : Nat → Velocity) :=
  let p := project axis (minus a b)
  let gs := ids.map fun i => (i,project axis (ts i))
  let D := recordScale p gs
  (D,iPair D p,rationalColumns D gs)

theorem row_binding (a b e c : Nat) (hpt : pointOf a=pointOf b) :
    contactRecord a b e c=row (termsOn (sheetOf a) (sheetOf b)) (contactDirection e)
      (face a c) (face b 0) (turn (pointOf a)) := by
  unfold contactRecord numberRecord row rationalColumns
  rw [base _ _ _ _ hpt]
  simp only [gen]

end RecordCache
end ConvexUnfolding.SectionK.ReliefPackets.Winding
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache.row_binding
