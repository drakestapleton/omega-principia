# Invoke from the repository root. Absolute paths for the 7a69d1e8 replay profile.
KERNEL ?= $(shell command -v evidentia_kernel_v2)
INGEST ?= $(shell command -v evidentia_l4e_ingest)
EXPORT ?= $(shell command -v lean4export)
SHA256 ?= shasum -a 256
E := replication/om4d02_obstructions/lean-export
SLABS := Om4d02Obstructions LegacyCausality LegacyPhase LegacySlab CrcLemmas PrefixCRC

.PHONY: replay rebuild
replay:
	@set -eu; d=$$(mktemp -d); trap 'rm -rf "$$d"' EXIT; \
	for n in $(SLABS); do \
	  echo "Replay $$n"; \
	  gzip -dc "$(E)/$$n.omev2.gz" > "$$d/$$n.omev2"; \
	  log="$(E)/logs/$$n.log"; \
	  sha=$$(awk 'length($$1)==64 && $$2 ~ /\.omev2$$/ {print $$1}' "$$log"); \
	  test "$${#sha}" = 64; printf '%s  %s\n' "$$sha" "$$d/$$n.omev2" | $(SHA256) -c -; \
	  root=$$(sed -n 's/^OMEV02_INGEST_OK .*slab_merkle_root=\([0-9a-f]*\) .*/\1/p' "$$log"); \
	  test "$${#root}" = 64; \
	  env -i PATH=/usr/bin:/bin "$(KERNEL)" --verify-v2 "$$d/$$n.omev2" > "$$d/receipt" || { cat "$$d/receipt"; exit 1; }; \
	  cat "$$d/receipt"; \
	  actual=$$(sed -n 's/^OMEV02_KERNEL_V2_PASS .*slab_merkle_root=\([0-9a-f]*\) .*/\1/p' "$$d/receipt"); \
	  test "$$actual" = "$$root" || { echo "Root mismatch in $$n" >&2; exit 1; }; \
	done
	@echo OM4D02_EXPORTED_REPLAY_PASS

rebuild:
	@set -eu; d=$$(mktemp -d); trap 'rm -rf "$$d"' EXIT; \
	lean --version | grep -F '4.36.0,'; \
	export LEAN_PATH="$$d"; \
	for m in Om4d02Obstructions Om4d01Mind4dLaw PrefixCRC; do \
	  f=proofs; if test "$$m" = PrefixCRC; then f="$(E)"; fi; \
	  lean -j1 --root="$$f" -o "$$d/$$m.olean" "$$f/$$m.lean"; \
	done; \
	for n in $(SLABS); do \
	  m=$$n; case "$$n" in Legacy*|CrcLemmas) m=Om4d01Mind4dLaw ;; esac; \
	  "$(EXPORT)" "$$m" -- $$(cat "$(E)/roots/$$n.txt") > "$$d/$$n.ndjson"; \
	  "$(INGEST)" "$$d/$$n.ndjson" "$$d/$$n.omev2"; \
	  gzip -dc "$(E)/$$n.omev2.gz" > "$$d/original"; \
	  cmp "$$d/original" "$$d/$$n.omev2"; \
	done
	@echo OM4D02_EXPORTED_REBUILD_PASS
