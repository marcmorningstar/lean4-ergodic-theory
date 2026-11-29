# Devcontainer

A minimal Lean 4 + Mathlib development container (Debian, elan, the `leanprover.lean4` VS Code
extension).

`post-create.sh` runs after the container is created: it installs the toolchain pinned in
`lean-toolchain` and downloads the precompiled Mathlib cache (`lake exe cache get`).

```bash
lake build      # build both libraries and the axiom audit (alias: make build)
make clean      # lake clean
```

Building with Mathlib needs at least 8 GB of RAM (16 GB recommended).
