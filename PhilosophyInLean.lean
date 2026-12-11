import PhilosophyInLean.Fitch
import PhilosophyInLean.Consequence

namespace PhilosophyInLean

/-- Every declaration the site reports on. `scripts/ExportAudit.lean` audits these. -/
def audited : List Lean.Name := Fitch.audited ++ Consequence.audited

end PhilosophyInLean
