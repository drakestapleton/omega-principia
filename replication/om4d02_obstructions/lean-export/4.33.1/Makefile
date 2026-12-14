# Reproduce the two whole modules with the 61ed15d6 kernel.
KERNEL ?= $(shell command -v evidentia_kernel_v2)
INGEST ?= $(shell command -v evidentia_l4e_ingest)
EXPORT ?= $(shell command -v lean4export)
SHA256 ?= shasum -a 256
E := replication/om4d02_obstructions/lean-export/4.33.1
PROOFS := Om4d02Obstructions Om4d01Mind4dLaw

.PHONY: replay rebuild
replay:
	@$(SHA256) -c "$(E)/inputs.sha256"
	@set -eu; d=$$(mktemp -d); trap 'rm -rf "$$d"' EXIT; \
	for n in $(PROOFS); do \
	  echo "Replay $$n"; \
	  gzip -dc "$(E)/$$n.omev2.gz" > "$$d/proof"; \
	  log="$(E)/logs/$$n.log"; \
	  sha=$$(awk 'length($$1)==64 && $$2 ~ /\.omev2$$/ {print $$1}' "$$log"); \
	  test "$${#sha}" = 64; printf '%s  %s\n' "$$sha" "$$d/proof" | $(SHA256) -c -; \
	  root=$$(sed -n 's/^OMEV02_INGEST_OK .*slab_merkle_root=\([0-9a-f]*\) .*/\1/p' "$$log"); \
	  test "$${#root}" = 64; \
	  env -i PATH=/usr/bin:/bin "$(KERNEL)" --verify-v2 "$$d/proof" --require-root "$$root" > "$$d/log" || { cat "$$d/log"; exit 1; }; \
	  cat "$$d/log"; \
	  actual=$$(sed -n 's/^OMEV02_KERNEL_V2_PASS .*slab_merkle_root=\([0-9a-f]*\) .*/\1/p' "$$d/log"); \
	  test "$$root" = "$$actual"; \
	  rc=0; env -i PATH=/usr/bin:/bin "$(KERNEL)" --verify-v2 "$$d/proof" --require-root "$$root" --no-axioms || rc=$$?; \
	  test "$$rc" = 73 || { echo "Expected axiom rejection, received $$rc" >&2; exit 1; }; \
	done
	@echo OM4D02_ORIGINAL_IMPORTS_PASS

rebuild:
	@$(SHA256) -c "$(E)/inputs.sha256"
	@set -eu; d=$$(mktemp -d); trap 'rm -rf "$$d"' EXIT; \
	lean --version | grep -F '4.33.1,'; \
	export LEAN_PATH="$$d"; \
	for n in $(PROOFS); do \
	  lean -j1 --root=proofs -o "$$d/$$n.olean" -DwarningAsError=true "proofs/$$n.lean"; \
	  "$(EXPORT)" "$$n" -- $$(cat "$(E)/../roots/$$n.txt") > "$$d/$$n.ndjson"; \
	  "$(INGEST)" "$$d/$$n.ndjson" "$$d/$$n.omev2"; \
	  gzip -dc "$(E)/$$n.omev2.gz" > "$$d/original"; \
	  cmp "$$d/original" "$$d/$$n.omev2"; \
	done
	@echo OM4D02_ORIGINAL_REBUILD_PASS
