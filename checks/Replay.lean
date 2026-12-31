import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-! Standalone diagnostic. It loads the project module as data, then replays only
the transitive dependencies of the named claims in a fresh kernel environment. -/

open Lean

def targets : List Name :=
  [`FW.exposes_of_extreme,
   `FW.Problem.energy_le,
   `FW.finite_hit,
   `FW.strong_finite_hit,
   `FW.Exposes.distance_before,
   `FW.Exposes.interval,
   `FW.Exposes.contract,
   `FW.Exposes.prefix_power,
   `FW.logarithmic_bound,
   `FW.logarithmic_hit,
   `FW.absolute_geometric,
   `FW.smooth_upper,
   `FW.strong_lower,
   `FW.exists_run,
   `FW.problem_of_smooth,
   `FW.polytope_finite,
   `FW.polytope_logarithmic,
   `FW.Quadratic.candidate_count,
   `FW.Quadratic.last_gap_exact,
   `FW.Quadratic.bound_of_gap,
   `FW.Quadratic.finite_horizon,
   `FW.Quadratic.uniform_test,
   `FW.Quadratic.exists_unique_minimum,
   `FW.Quadratic.polytope_dichotomy,
   `FrankWolfe.Tetra.feasible_iff,
   `FrankWolfe.Tetra.vertex_iff_extreme,
   `FrankWolfe.Tetra.start_mem_interior,
   `FrankWolfe.Tetra.step_iff,
   `FrankWolfe.Tetra.tetrahedron,
   `FrankWolfe.Tetra.FirstHit.arbitrary_runs,
   `FrankWolfe.Tetra.reciprocal,
   `FrankWolfe.Tetra.unbounded,
   `FrankWolfe.Tetra.orbit_valid,
   `FrankWolfe.Tetra.no_uniform_relative_rate,
   `FrankWolfe.Tetra.grad_eq,
   `FrankWolfe.Tetra.tetra_problem,
   `FrankWolfe.Tetra.full_run,
   `FrankWolfe.Tetra.exact_iff,
   `FrankWolfe.Tetra.exact_from,
   `FrankWolfe.Tetra.exact_orbit,
   `FrankWolfe.Tetra.exact_hits,
   `FrankWolfe.Tetra.precise_time,
   `FrankWolfe.Tetra.exact_unbounded,
   `FrankWolfe.Tetra.pointwise_not_uniform,
   `FrankWolfe.Tetra.absolute_not_relative,
   `PlanarFW.Run.bound,
   `PlanarFW.Run.bound_of_linear_ne_zero,
   `PlanarFW.uniform_hitting,
   `PlanarFW.Quadratic.exists_run,
   `PlanarFW.Quadratic.uniform_hitting,
   `FW.Quartic.strict_convex,
   `FW.Quartic.not_strongConvexOn,
   `FW.Quartic.hasFDerivAt_cost,
   `FW.Quartic.gradient_lipschitz,
   `FW.Quartic.vertices,
   `FW.Quartic.finite,
   `FW.Quartic.slow_family,
   `FW.Quartic.polynomial_error,
   `FW.Quartic.no_uniform_log,
   `FW.Quartic.no_absolute_geometric,
   `FW.exists_exposing_normal,
   `FW.exposed_diameter,
   `FW.prescribed_bound,
   `reciprocal_bounds,
   `FW.Quadratic.tightPairs_finite,
   `FW.Quadratic.tight_hull,
   `FW.Quadratic.tightPairs_nonempty,
   `FW.Quadratic.face_step,
   `FW.Quadratic.penultimate_pair,
   `FW.Quadratic.pair_minimum,
   `FW.Quadratic.face_horizon,
   `FW.Quadratic.support_suffix,
   `FW.Quadratic.suffix_score,
   `FW.Quadratic.suffix_linear,
   `FW.Quadratic.interior_after,
   `FW.Quadratic.radius_on_hull,
   `FW.Quadratic.two_horizons,
   `FW.Quadratic.tight_linear,
   `FW.geometric_error,
   `FW.Quartic.slow_error,
   `FW.Quadratic.direct_near,
   `FW.Quadratic.near_failure,
   `FW.Quadratic.one_step_on_line,
   `FW.Quadratic.pointwise_iff,
   `PlanarFW.Smooth.strip_bound,
   `PlanarFW.Smooth.uniform_hitting,
   `FW.Exposes.relative_floor,
   `FW.Exposes.common_of_reduction,
   `FW.uniform_relative_iff,
   `FW.block_reduction_iff,
   `FW.nearly_unchanged,
   `FrankWolfe.Tetra.relative_supremum]

def dependencies (env : Environment) (roots : List Name)
    (report : Bool) : IO (Std.HashMap Name ConstantInfo) := do
  let mut stack := roots
  let mut seen : Std.HashMap Name ConstantInfo := {}
  repeat
    let name :: rest := stack | break
    stack := rest
    if seen.contains name then continue
    let some decl := env.find? name | throw <| IO.userError s!"missing {name}"
    if decl.isPartial || decl.isUnsafe then
      throw <| IO.userError s!"partial or unsafe declaration in closure: {name}"
    if let .axiomInfo _ := decl then
      unless [`propext, `Classical.choice, `Quot.sound].contains name do
        throw <| IO.userError s!"additional axiom: {name}"
      if report then IO.println s!"axiom {name}"
    seen := seen.insert name decl
    for dep in decl.getUsedConstantsAsSet do
      unless seen.contains dep do stack := dep :: stack
    if let .inductInfo val := decl then stack := val.all ++ stack
    if let .quotInfo _ := decl then stack := `Eq :: stack
  return seen

/-- For the dependency check, start at declaration values (excluding their signatures).
Keep paths within the project except for the final dependency. -/
def path (env : Environment) (source target : Name) : Option (List Name) := Id.run do
  let mut stack := [[source]]
  let mut visited : NameSet := {}
  repeat
    let (s :: prev) :: rest := stack | break
    stack := rest
    if s == target then return some (s :: prev).reverse
    if visited.contains s then continue
    visited := visited.insert s
    let some decl := env.find? s | continue
    let some v := decl.value? (allowOpaque := true) | continue
    if v.getUsedConstants.contains target then return some (target :: s :: prev).reverse
    for dep in v.getUsedConstants do
      if dep == target || dep.toString.contains "FW." || dep.toString.contains "FrankWolfe." then
        stack := (dep :: s :: prev) :: stack
  return none

def needed : List (Name × Name) :=
  [(`FW.polytope_logarithmic, `FW.exposes_of_extreme),
   (`FW.polytope_logarithmic, `FW.smooth_upper),
   (`FW.polytope_logarithmic, `FW.strong_lower),
   (`FW.polytope_logarithmic, `FW.logarithmic_bound),
   (`FW.polytope_logarithmic, `FW.absolute_geometric),
   (`FW.logarithmic_bound, `FW.Exposes.contract),
   (`FW.polytope_finite, `FW.finite_hit),
   (`FW.Quadratic.uniform_test, `FW.Quadratic.finite_horizon),
   (`FW.Quadratic.polytope_dichotomy, `FW.Quadratic.finite_horizon),
   (`FW.Quadratic.polytope_dichotomy, `FW.logarithmic_bound),
   (`FrankWolfe.Tetra.pointwise_not_uniform, `FrankWolfe.Tetra.unbounded),
   (`FrankWolfe.Tetra.pointwise_not_uniform, `FW.strong_finite_hit),
   (`FrankWolfe.Tetra.absolute_not_relative, `FW.absolute_geometric),
   (`FrankWolfe.Tetra.absolute_not_relative, `FrankWolfe.Tetra.no_uniform_relative_rate),
   (`FrankWolfe.Tetra.precise_time, `FrankWolfe.Tetra.FirstHit.arbitrary_runs),
   (`PlanarFW.Quadratic.uniform_hitting, `PlanarFW.uniform_hitting),
   (`FW.Quartic.slow_family, `FW.finite_hit),
   (`FW.Quartic.slow_family, `FW.Quartic.hasFDerivAt_cost),
   (`FW.Quartic.no_absolute_geometric, `FW.Quartic.polynomial_error),
   (`FW.prescribed_bound, `FW.problem_of_smooth),
   (`FW.prescribed_bound, `FW.logarithmic_hit),
   (`FW.prescribed_bound, `FW.exposed_diameter),
   (`reciprocal_bounds, `FrankWolfe.Tetra.reciprocal),
   (`FW.Quadratic.penultimate_pair, `FW.Quadratic.last_gap_exact),
   (`FW.Quadratic.penultimate_pair, `FW.Quadratic.output_orthogonal),
   (`FW.Quadratic.two_horizons, `FW.Quadratic.tightPairs_nonempty),
   (`FW.Quadratic.two_horizons, `FW.Quadratic.penultimate_pair),
   (`FW.Quadratic.two_horizons, `FW.Quadratic.face_horizon),
   (`FW.Quadratic.two_horizons, `FW.Quadratic.suffix_score),
   (`FW.Quadratic.two_horizons, `FW.Quadratic.interior_after),
   (`FW.Quadratic.tight_linear, `FW.Quadratic.suffix_linear),
   (`FW.Quadratic.tight_linear, `FW.Quadratic.tightPairs_nonempty),
   (`FW.Quadratic.tight_linear, `FW.Quadratic.penultimate_pair),
   (`FW.geometric_error, `FW.Exposes.initial_distance),
   (`FW.Quartic.slow_error, `FW.Quartic.slow_prefix),
   (`FW.Quadratic.direct_near, `FW.Quadratic.penultimate_pair),
   (`FW.Quadratic.near_failure, `FW.Quadratic.direct_near),
   (`FW.Quadratic.near_failure, `FW.Quadratic.pair_minimum),
   (`FW.Quadratic.pointwise_iff, `FW.Quadratic.near_failure),
   (`FW.Quadratic.pointwise_iff, `FW.Quadratic.one_step_on_line),
   (`FW.Quadratic.pointwise_iff, `FW.Quadratic.polytope_dichotomy),
   (`FW.Quadratic.pointwise_iff, `FW.Quadratic.run_exists),
   (`PlanarFW.Smooth.uniform_hitting, `PlanarFW.Smooth.strip_bound),
   (`PlanarFW.Smooth.uniform_hitting, `FW.problem_of_smooth),
   (`PlanarFW.Smooth.uniform_hitting, `FW.Problem.energy_le),
   (`PlanarFW.Smooth.strip_bound, `PlanarFW.count_slopes),
   (`PlanarFW.Smooth.strip_bound, `PlanarFW.det_cross),
   (`FW.Exposes.relative_floor, `FW.Exposes.distance_before),
   (`FW.Exposes.relative_floor, `FW.Exposes.close),
   (`FW.uniform_relative_iff, `FW.Exposes.relative_floor),
   (`FW.block_reduction_iff, `FW.Exposes.relative_floor),
   (`FW.nearly_unchanged, `FW.block_reduction_iff),
   (`FrankWolfe.Tetra.relative_supremum, `FW.nearly_unchanged),
   (`FrankWolfe.Tetra.relative_supremum, `FrankWolfe.Tetra.pointwise_not_uniform)]

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  withImportModules #[{module := `ExactTermination}] {} fun env => do
    for (a, b) in needed do
      let some p := path env a b | throw <| IO.userError s!"missing path {a} -> {b}"
      IO.println (String.intercalate " -> " (p.map toString))
    let ds ← dependencies env targets true
    IO.println s!"replaying {ds.size} declarations into an empty environment"
    let checked ← (← mkEmptyEnvironment).replay ds
    for k in targets do
      let some (.thmInfo src) := env.find? k | throw <| IO.userError s!"not a theorem: {k}"
      let some recd := checked.toKernelEnv.find? k | throw <| IO.userError s!"not replayed: {k}"
      let .thmInfo dst := recd | throw <| IO.userError s!"not replayed as theorem: {k}"
      unless src.type == dst.type && src.value == dst.value do
        throw <| IO.userError s!"type or body changed: {k}"
      IO.println s!"checked {k}"
    IO.println "kernel replay passed"
