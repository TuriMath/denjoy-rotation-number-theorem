import Theorems.DenjoyRotationNumber.A
import Theorems.DenjoyRotationNumber.Reduction
import Theorems.DenjoyRotationNumber.Core

/-!
# Denjoy's theorem on rotation number: proof (Euler)

`Reduction.lean`: Poincaré's semiconjugacy is a conjugacy when there is no wandering interval, and a
conjugacy gives dense orbits and returning intervals (`A_of_core`).
`Core.lean`: no wandering interval (`denjoyCore`), via Denjoy's inequality (`DenjoyIneq.lean`),
closest returns and a pigeonhole bound (`Combinatorics.lean`).
-/

namespace TuriMath.DenjoyRotationNumber

theorem main : A.Statement := A_of_core denjoyCore

end TuriMath.DenjoyRotationNumber
