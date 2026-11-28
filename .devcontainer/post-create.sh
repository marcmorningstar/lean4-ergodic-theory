#!/bin/bash
# Post-create script for the Lean 4 devcontainer: installs the pinned toolchain and fetches the
# precompiled Mathlib cache.

set -e

echo "=== Lean 4 devcontainer setup ==="

# 1. Install the toolchain pinned in lean-toolchain.
TOOLCHAIN=$(tr -d '[:space:]' < lean-toolchain)
echo "Installing toolchain: $TOOLCHAIN"
elan default "$TOOLCHAIN"

# 2. Fetch the precompiled Mathlib cache. `lake update` is deliberately not run: the committed
#    lake-manifest.json pins the dependency revisions that match lean-toolchain and the cache.
echo "Fetching the precompiled Mathlib cache (this may take a few minutes)..."
lake exe cache get || echo "WARNING: cache get failed; Mathlib will be built from source."

echo ""
echo "=== Setup complete ==="
echo "Lean version: $(lean --version)"
echo "Lake version: $(lake --version)"
