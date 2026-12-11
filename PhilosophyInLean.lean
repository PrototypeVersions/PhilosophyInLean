import PhilosophyInLean.Fitch
import PhilosophyInLean.Consequence
import PhilosophyInLean.RussellMyhill

namespace PhilosophyInLean

/-- Every declaration the site reports on. `scripts/ExportAudit.lean` audits these. -/
def audited : List Lean.Name := Fitch.audited ++ Consequence.audited ++ RussellMyhill.audited

end PhilosophyInLean
