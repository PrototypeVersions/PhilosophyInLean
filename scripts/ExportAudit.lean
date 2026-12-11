/-
Writes `site/data/audit.json`: for every declaration in `PhilosophyInLean.audited`,
what Lean itself reports about it.

* `hypotheses`: each hypothesis of a theorem, its head constant (which premise it is),
  and whether the proof term actually uses it.
* `axioms`: Lean's own axiom report (as in `#print axioms`). `Classical.choice`
  appearing here means the proof uses classical logic.
* `conjuncts`: for countermodel theorems, the premises the model satisfies
  (and, when negated, violates).

Run from the repository root:  lake env lean scripts/ExportAudit.lean
-/
import Lean
import PhilosophyInLean

open Lean Meta

namespace AuditExport

partial def conjuncts (e : Expr) : List Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then conjuncts e.appFn!.appArg! ++ conjuncts e.appArg! else [e]

def headName? (e : Expr) : Option Name := e.consumeMData.getAppFn.constName?

def nameJson (n : Option Name) : Json := toJson (n.map fun m => m.toString)

def conjunctJson (e : Expr) : Json :=
  let e := e.consumeMData
  if e.isAppOfArity ``Not 1 then
    Json.mkObj [("head", nameJson (headName? e.appArg!)), ("negated", toJson true)]
  else
    Json.mkObj [("head", nameJson (headName? e)), ("negated", toJson false)]

def ppStr (e : Expr) : MetaM String := do
  return toString (← ppExpr e)

def auditDecl (n : Name) : MetaM Json := do
  let env ← getEnv
  let some ci := env.find? n | throwError "unknown declaration {n}"
  let doc ← findDocString? env n
  let axs ← collectAxioms n
  let base : List (String × Json) :=
    [("name", toJson n.toString), ("doc", toJson doc),
     ("axioms", toJson (axs.map fun a => a.toString))]
  match ci with
  | .thmInfo val =>
    let statement ← ppStr val.type
    let (hyps, concl) ← forallTelescope val.type fun xs body => do
      let mut hs : Array (String × Option Name) := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        hs := hs.push (d.userName.eraseMacroScopes.toString, headName? d.type)
      return (hs, (conjuncts body).map conjunctJson)
    let flags ← lambdaTelescope val.value fun ys body => do
      let mut fs : Array (Option Bool) := #[]
      for i in [0:hyps.size] do
        match ys[i]? with
        | some y =>
          let fid := y.fvarId!
          let mut u := body.containsFVar fid
          for j in [i+1:ys.size] do
            match ys[j]? with
            | some z =>
              let t ← inferType z
              if t.containsFVar fid then u := true
            | none => pure ()
          fs := fs.push (some u)
        | none => fs := fs.push none
      return fs
    let hypJson : Array Json := (hyps.zip flags).map fun ((nm, hd), used) =>
      Json.mkObj [("name", toJson nm), ("head", nameJson hd), ("used", toJson used)]
    return Json.mkObj (base ++
      [("kind", toJson "theorem"), ("statement", toJson statement),
       ("hypotheses", toJson hypJson), ("conjuncts", toJson concl)])
  | .defnInfo val =>
    let statement ← lambdaTelescope val.value fun _ body => ppStr body
    return Json.mkObj (base ++ [("kind", toJson "def"), ("statement", toJson statement)])
  | _ => return Json.mkObj (base ++ [("kind", toJson "other")])

end AuditExport

#eval show MetaM Unit from do
  let mut out : Array Json := #[]
  for n in PhilosophyInLean.audited do
    out := out.push (← AuditExport.auditDecl n)
  let j := Json.mkObj
    [("lean_version", toJson Lean.versionString), ("declarations", Json.arr out)]
  IO.FS.createDirAll "site/data"
  IO.FS.writeFile "site/data/audit.json" (j.pretty ++ "\n")
  IO.println s!"Audited {out.size} declarations."
