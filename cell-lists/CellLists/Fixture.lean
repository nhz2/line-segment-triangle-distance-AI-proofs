import CellLists.Model

/-! Replay the runs in `Fixtures/`, comparing every callback field bit for bit. -/
namespace CellLists.Fixture
open FP.IEEE FP.IEEE.Interchange DistanceAccuracy.IEEEAlgorithm

structure Case where
  kind : ℕ
  size : List ℤ
  spacing : ℕ
  objs : List (List ℕ)
  added : List Bool
  pos : List ℕ
  cutoff : ℕ
  stop : ℕ
  /-- the ID and the bits of `sep` and the entry for each call, or an `InexactError` -/
  calls : Option (List (ℕ × List ℕ))

variable (I : Interchange) [I.Valid]

def vec (l : List ℕ) : Vec3 I := ![BitVec.ofNat _ (l.getD 0 0), BitVec.ofNat _ (l.getD 1 0), BitVec.ofNat _ (l.getD 2 0)]
def bits (v : Vec3 I) : List ℕ := [(v 0).toNat, (v 1).toNat, (v 2).toNat]

def run {E : Type} (add : Grid I E → List ℕ → ℕ → Exec (Grid I E))
    (q : (E → Vec3 I → List (ℕ × List ℕ) → List (ℕ × List ℕ) × Bool) → Grid I E → Vec3 I →
      I.Word → List (ℕ × List ℕ) → Exec (List (ℕ × List ℕ)))
    (show_ : E → ℕ × List ℕ) (c : Case) : Bool := Id.run do
  -- Do not let getD pad a missing coordinate or zip drop an insertion.
  if c.kind > 2 || c.size.length != 3 || c.pos.length != 3 ||
      c.objs.length != c.added.length || c.objs.any (fun o => o.length != 3 * (c.kind + 1)) then
    return false
  match Grid.new I (E := E) ![c.size.getD 0 0, c.size.getD 1 0, c.size.getD 2 0] (BitVec.ofNat _ c.spacing) with
  | .error _ => return false
  | .ok g0 =>
    let mut g := g0
    let mut id := 0
    for (o, ok) in c.objs.zip c.added do
      id := id + 1
      match add g o id with
      | .ok g' => if !ok then return false else g := g'
      | .error .argument | .error .inexact => if ok then return false
      | .error _ => return false
    let f := fun e sep (out : List (ℕ × List ℕ)) =>
      let (i, b) := show_ e
      (out ++ [(i, bits I sep ++ b)], decide (out.length + 1 < c.stop))
    match q f g (vec I c.pos) (BitVec.ofNat _ c.cutoff) [], c.calls with
    | .error .inexact, none => return true
    | .ok l, some l' => return l == l'
    | _, _ => return false

def check (c : Case) : Bool :=
  match c.kind with
  | 0 => run I (fun g o id => pointAdd I g (vec I o) id) (pointQuery I) (fun e => (e.id, bits I e.pos)) c
  | 1 => run I (fun g o id => segAdd I g (vec I o) (vec I (o.drop 3)) id) (segQuery I)
      (fun e => (e.id, bits I e.p0 ++ bits I e.dHat ++ [e.tmin.toNat, e.packedTmax.toNat])) c
  | _ => run I (fun g o id => triAdd I g ![vec I o, vec I (o.drop 3), vec I (o.drop 6)] id) (triQuery I)
      (fun e => (e.id, e.boxEnds.toNat :: (bits I (e.tri 0) ++ bits I (e.tri 1) ++ bits I (e.tri 2)))) c

def checkAll (cs : List Case) : IO Unit := do
  let bad := (cs.zipIdx).filter fun (c, _) => !check I c
  unless bad.isEmpty do throw (IO.userError s!"cases that differ: {bad.map (·.2)}")
  IO.println s!"{cs.length} cases match"
end CellLists.Fixture
