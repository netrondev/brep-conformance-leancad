# brep-conformance-leancad

The [brep-conformance](https://github.com/springcraft-ai/brep-conformance) adapter for
[leancad](https://github.com/netrondev/leancad), a B-rep kernel in Lean 4.

It is one Lean program, `leancad-adapter`, that reads the suite's line protocol on stdin with
Lean's own `Lean.Data.Json` and answers each request with leancad's call for it. One process serves
a worker for the whole run. Numbers are read exactly as the request writes them, as rationals, which
is what leancad's exact arithmetic takes.

## Build

leancad is checked out beside this directory (`../leancad`, commit `73e9caf`). With
[elan](https://github.com/leanprover/elan):

```
lake build                         # .lake/build/bin/leancad-adapter
brep-conformance --adapter .lake/build/bin/leancad-adapter --skip-nist --family booleans/
```

`LEANCAD_ADAPTER_LOG=FILE` appends each request and its time to `FILE`.

## What it maps

| Request | leancad |
|---|---|
| `box`, `cylinder`, `sphere`, `torus`, `cone` | `block`, `cylinder`, `ball`, `ring`, `frustum` (from its wider end; of equal radii its `cylinder`), placed by `Solid.placed` |
| `extrude` | `extrudePath` of one outline of lines and circular arcs, placed |
| `revolve` | `revolvePath`, a whole turn only, placed |
| `union`, `intersection`, `difference`, `union_all`, `difference_all` | `∪`, `∩`, `\`, `unions`, `cuts` |
| `transform` | `Solid.placed` |
| `fillet` | `filleted` |
| `chamfer`, `chamfer_two`, `chamfer_distances` (one distance) | `bevelled` with `Bevel.two` |
| `offset` | `grown` |
| `offset_faces`, `delete_faces`, `move_faces` | `edited`, the named faces' surfaces moved out (`Surf.out`), deleted, or placed |
| `shell` | `Solid.shell` |
| `draft` | `drafted` |
| `volume`, `area` | `Brep.measure` of `Solid.boundary` |
| `check` | `Solid.boundary`, and whether every edge has a face on each side (`Brep.closed`) |
| `classify` | `Solid.holds`: `in` or `out` |
| `write_step` | `Solid.step` |

Everything else is left out of `supports`, or refused as `unsupported` where leancad lacks the
function for those arguments: profiles with holes or with conic, blend-section or spline segments; a
revolution short of a whole turn; chamfers of unequal distances in one call; a face point that lies
on more than one face. leancad's errors carry no kind, so each of its refusals is `failed`.

## What the adapter does that is not a call

- **Frames and motions.** `Solid.placed` takes only axes exactly square to each other and of one
  length. A frame, `transform` or `move_faces` matrix whose decimals are that is passed as it is.
  One that is square only to rounding is passed as the nearest rational rotation: its unit
  quaternion rounded to a grid of 2⁻⁴⁴ (about 6·10⁻¹⁴), times the scale (for `transform`, the
  simplest rational within 10⁻¹⁴ of it). A `draft` pull that is not exactly of length one is
  passed as a rational unit vector, by its stereographic place on the same grid.
- **Angles.** An angle in radians (a draft's, an arc's ends) goes to leancad's `degrees` as the
  simplest rational number of degrees within 10⁻¹¹° of it, so that a quarter turn written in
  doubles is 90.
- **Profiles.** A corner at an arc is where the arc's own centre, radius and angle put it, exactly
  on its circle; a corner between two lines is their point. A whole circle is given as its two
  halves.
- **Naming.** An edge is named by the nearest edge of `Brep.make` within 10·ε (1e-6 mm) of the
  point, by the distance to leancad's own curve between its ends, and passed to leancad as the
  point at which its `corners'` asks of that edge. A face is named by the surface of the boundary
  within 10·ε of the point, which is how leancad's edits pick faces; a point within 10·ε of more
  than one is `unsupported`. leancad has no distance query, so these distances are the adapter's,
  measured on leancad's curves and surfaces.

## Licence

MIT or Apache-2.0, at your option: [LICENSE-MIT](LICENSE-MIT) and [LICENSE-APACHE](LICENSE-APACHE).
