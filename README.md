# brep-conformance-leancad

The [brep-conformance](https://github.com/springcraft-ai/brep-conformance) adapter for
[leancad](https://github.com/netrondev/leancad), a B-rep kernel in Lean 4.

It is one Lean program, `leancad-adapter`, that reads the suite's line protocol on stdin with
Lean's own `Lean.Data.Json` and answers each request with one call of leancad's `LeanKernel.Api`,
which takes the protocol's arguments as they are written: numbers as exact rationals, frames,
profiles, and edges and faces named by points. leancad's refusals carry their kind (`unsupported`,
`invalid`, `failed`), which the adapter passes on. It holds the solids by handle, keeps each
solid's boundary once made, and adds nothing of its own. One process serves a worker for the whole
run.

## Build

leancad's branch `conformance` is checked out beside this directory (`../leancad`). With
[elan](https://github.com/leanprover/elan):

```
lake build                         # .lake/build/bin/leancad-adapter
brep-conformance --adapter .lake/build/bin/leancad-adapter --skip-nist --family booleans/
```

`LEANCAD_ADAPTER_LOG=FILE` appends each request and its time to `FILE`.

## What it offers

`box`, `cylinder`, `sphere`, `torus`, `cone`, `extrude`, `revolve`, `union`, `intersection`,
`difference`, `union_all`, `difference_all`, `transform`, `fillet`, `chamfer`, `chamfer_two`,
`chamfer_distances`, `offset`, `offset_faces`, `delete_faces`, `move_faces`, `shell`, `draft`,
`volume`, `area`, `classify`, `check` and `write_step`. Any other command is `unsupported`.
What each does, and how leancad reads its arguments, is in leancad's `LeanKernel/Api.lean`.

## Licence

MIT or Apache-2.0, at your option: [LICENSE-MIT](LICENSE-MIT) and [LICENSE-APACHE](LICENSE-APACHE).
