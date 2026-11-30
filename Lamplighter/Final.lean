import Lamplighter.Main
import Lamplighter.Periodic

/-!
# The final theorem

Every Borel action of the lamplighter group `ℤ₂ ≀ ℤ` on a standard Borel space has a hyperfinite
orbit equivalence relation. The proof assumes three published results, stated as `Prop`s:
* `JKL_Statement`: Jackson–Kechris–Louveau, finite-index extensions of hyperfinite CBERs;
* `IntervalExhaustion_Statement`: aperiodic Borel `ℤ`-actions admit an exhaustion by
  finite interval relations (Slaman–Steel / Weiss);
* `CJMST_Statement`: free Borel actions of `ℤ₂ ≀ ℤ` are hyperfinite
  (Conley–Jackson–Marks–Seward–Tucker-Drob).
-/

namespace Lamplighter

theorem lamplighter_hyperfinite (hJKL : JKL_Statement) (hInt : IntervalExhaustion_Statement)
    (hC : CJMST_Statement) {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (L : LAction X 1) : Hyperfinite L.orb :=
  main (L := L) hJKL hInt (periodicCase hJKL hInt hC)

end Lamplighter
