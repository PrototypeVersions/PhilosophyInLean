import PhilosophyInLean.Fitch
import PhilosophyInLean.Consequence
import PhilosophyInLean.RussellMyhill
import PhilosophyInLean.Myers

namespace PhilosophyInLean

/-- Every declaration the site reports on. `scripts/ExportAudit.lean` audits these. -/
def audited : List Lean.Name := Fitch.audited ++ Consequence.audited ++ RussellMyhill.audited ++ Myers.audited

end PhilosophyInLean
