# Lean 4 formal verification

This directory contains a separate Lean 4 specification for the mathematical
models used by the C17 engine. It is not linked into or required by the C
application; build it only when formal proofs are needed.

These are proofs about the stated real-valued mathematical models, not proofs
about the C executable. Observational inputs and physical assumptions (such as
eccentricity, albedo, emissivity, Q factor, and masses) are not independently
validated by Lean.

## Build

From the repository root:

```text
make formal-check
```

Or directly:

```text
cd formal
lake build
```

The Lean toolchain is pinned in `lean-toolchain` and Lake resolves Mathlib.

## Organization

- `Kepler186f/Constants.lean` - the small set of normalized model constants
  and physical assumptions used in the proofs.
- `Kepler186f/KeplerThirdLaw.lean` - algebraic Kepler's Third Law results.
- `Kepler186f/Orbital/Definitions.lean` - reusable orbital formulas.
- `Kepler186f/Orbital/KeplerEquation.lean` - Kepler equation identities.
- `Kepler186f/Orbital/OrbitalMechanics.lean` - semi-major/minor and periapsis
  relations.
- `Kepler186f/Energy/StellarFlux.lean` - inverse-square flux and absorbed power.
- `Kepler186f/Thermal/Temperature.lean` - equilibrium and one-layer temperature
  identities.
- `Kepler186f/Tidal/TidalMechanics.lean` - tidal-heating and Roche-limit
  identities.
- `Kepler186f/Habitability/HabitableZone.lean` - interval membership and HZ
  midpoint/width results.

## Relationship to the C engine

The models share formulas with the C code, but there is no formal connection
between Lean declarations and C functions. In particular:

- The Kepler Third Law module defines the two-body period formula using both
  primary and secondary masses. The C semi-major-axis calculation uses only
  stellar mass, i.e. the test-particle approximation.
- The thermal proofs cover the fourth-power equilibrium expression and the
  one-layer multiplier, not the C temperature outputs as a whole. In
  `temperature.c`, the one-layer equation gives a fourth-power factor of `3`
  at emissivity `1`; its adjacent comment says the factor tends to `2`.
- The tidal theorem covers the unthresholded `e²` heating coefficient under
  positivity assumptions for `k2` and `Q`. The C routine returns zero for
  eccentricities below `1e-10`; its Love-number calculation, lock timescale,
  and numerical Roche-limit calculation are not proved here. The implemented
  Love-number denominator also combines rigidity (pressure) with an
  acceleration-valued term, so its dimensions do not form a dimensionless
  ratio as written.
- The habitable-zone results concern interval arithmetic only; they do not
  prove the Kopparapu coefficient polynomial or its astrophysical validity.
- Planck integration, Simpson's rule, and Newton-Raphson convergence are not
  formalized. These numerical routines would need a separate error-bound model.
