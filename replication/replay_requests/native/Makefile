# Invoke from omega-principia. Set absolute tool paths if needed.
ZINGA ?= $(shell command -v zinga)
STORE ?= $(shell command -v evidentia_store)
KERNEL ?= $(shell command -v evidentia_kernel_v2)
PROOF := replication/replay_requests/native
BASE := $(PROOF)/ReplayMasks
ROOT := a91f832ebff72bee49d344883f480f60a799d410b55641ea963056e459e1baa9
OTHER := 140645849a86dee1276d3b321779ab9435c4364a9d0a6767510794af3bacd3bf
Z := env -i PATH=/usr/bin:/bin "$(ZINGA)"
K := env -i PATH=/usr/bin:/bin "$(KERNEL)"
S := env -i PATH=/usr/bin:/bin "$(STORE)"

.PHONY: verify replay reject
verify: replay reject
	@echo REPLAY_MASKS_ZINGA_PASS

replay:
	@test -x "$(ZINGA)" && test -x "$(STORE)" && test -x "$(KERNEL)" || { echo "Set ZINGA, STORE and KERNEL to absolute paths" >&2; exit 1; }
	@$(Z) derive-evp-manifest omega-principia "$(PROOF)" --check "$(PROOF)/evid.manifest"
	@set -eu; d=$$(mktemp -d); trap 'rm -rf "$$d"' EXIT; \
	$(S) author "$(BASE).evp" "$$d/rebuilt.omev2"; \
	cmp "$(BASE).omev2" "$$d/rebuilt.omev2"; \
	$(S) goals "$$d/rebuilt.omev2" > "$$d/goals.txt"; \
	cmp "$(PROOF)/goals.txt" "$$d/goals.txt"; \
	$(K) --verify-v2 "$$d/rebuilt.omev2" --no-axioms --require-root $(ROOT); \
	$(Z) verify-proofs "$(KERNEL)" "$$d/rebuilt.omev2" $(ROOT)

reject:
	@set -eu; d=$$(mktemp -d); trap 'rm -rf "$$d"' EXIT; \
	rc=0; $(Z) verify-proofs "$(KERNEL)" "$(BASE).omev2" $(OTHER) || rc=$$?; test "$$rc" = 74; \
	gzip -dc "replication/replay_requests/ReplayRequests-433.omev2.gz" > "$$d/imported.omev2"; \
	rc=0; $(Z) verify-proofs "$(KERNEL)" "$$d/imported.omev2" $(OTHER) || rc=$$?; test "$$rc" = 73; \
	cp "$(PROOF)/evid.manifest" "$$d/changed.manifest"; \
	printf 'x' >> "$$d/changed.manifest"; \
	rc=0; $(Z) derive-evp-manifest omega-principia "$(PROOF)" --check "$$d/changed.manifest" || rc=$$?; test "$$rc" = 68; \
	sed 's/Replay.count 75)/Replay.count 74)/' "$(BASE).evp" > "$$d/count.evp"; \
	sed 's/(Core.orB f g) h/(Core.orB f g) Bool.true/' "$(BASE).evp" > "$$d/guard.evp"; \
	sed 's/(Replay.sum (fun b Bool p))/p/' "$(BASE).evp" > "$$d/free.evp"; \
	for q in count guard free; do \
	  if cmp -s "$$d/$$q.evp" "$(BASE).evp"; then exit 1; fi; \
	  $(S) author "$$d/$$q.evp" "$$d/$$q.omev2"; \
	  $(S) inspect "$$d/$$q.omev2" > "$$d/info"; \
	  root=$$(sed -n 's/.*slab_merkle_root=\([0-9a-f]*\) .*/\1/p' "$$d/info"); \
	  test "$${#root}" = 64; test "$$root" != "$(ROOT)"; \
	  rc=0; $(K) --verify-v2 "$$d/$$q.omev2" --no-axioms --require-root "$$root" || rc=$$?; test "$$rc" = 76; \
	  rc=0; $(Z) verify-proofs "$(KERNEL)" "$$d/$$q.omev2" "$$root" || rc=$$?; test "$$rc" = 76; \
	  echo "$$q root=$$root rc=$$rc"; \
	done
