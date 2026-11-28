.PHONY: help build test lint blueprint checkdecls clean

help: ## List the targets
	@grep -E '^[a-z]+:.*## ' $(MAKEFILE_LIST) | awk -F':.*## ' '{printf "  %-11s %s\n", $$1, $$2}'

build: ## Build the library and the axiom audit
	lake build

test: ## Run the axiom audit (test/AxiomAudit.lean)
	lake test

lint: ## Run Mathlib's environment linter on both libraries
	lake exe runLinter OperatorEntropy
	lake exe runLinter ErgodicTheory

blueprint: ## Build the blueprint PDF and web version (needs leanblueprint)
	leanblueprint pdf
	leanblueprint web

# Same extraction as .github/workflows/push.yml (\lean{...} arguments may span several lines).
EXTRACT = while (/\\lean\{([^}]*)\}/g) { for (split /,/, $$1) {
EXTRACT += s/^\s+|\s+$$//g; print "$$_\n" if length } }

checkdecls: ## Check that every blueprint \lean{...} declaration exists
	cat blueprint/src/chapters/*.tex | perl -0777 -ne '$(EXTRACT)' | sort -u > blueprint/lean_decls
	lake exe checkdecls blueprint/lean_decls

clean: ## Remove local build artifacts (keeps the dependency cache)
	lake clean
