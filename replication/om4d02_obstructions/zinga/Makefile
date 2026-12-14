# Invoke from omega-principia. Set absolute tool paths if needed.
ZINGA ?= $(shell command -v zinga)
STORE ?= $(shell command -v evidentia_store)
KERNEL ?= $(shell command -v evidentia_kernel_v2)
SHA256 ?= shasum -a 256
PROOF := proofs/Om4d02Native
BASE := $(PROOF)/Om4d02Ring
FIXTURE := replication/om4d02_obstructions/zinga
OMP := paper/om4d02_obstructions.omp
X0 := 0xf653d8a80c2712a5
ROOT := 5e5f8907a330a5b56a2769682feff5fe74143b5e6b6d484068762992e58132b1
Z := env -i PATH=/usr/bin:/bin "$(ZINGA)"
K := env -i PATH=/usr/bin:/bin "$(KERNEL)"
S := env -i PATH=/usr/bin:/bin "$(STORE)"

.PHONY: verify replay reject
verify: replay reject
	@echo OM4D02_ZINGA_PASS

replay:
	@test -x "$(ZINGA)" && test -x "$(STORE)" && test -x "$(KERNEL)" || { echo "Set ZINGA, STORE and KERNEL to absolute paths" >&2; exit 1; }
	@$(SHA256) -c "$(FIXTURE)/inputs.sha256"
	@$(Z) verify-capsule "$(OMP)" $(X0)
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
	cp "$(OMP)" "$$d/bad.omp"; \
	printf '\000' | dd of="$$d/bad.omp" bs=1 seek=0 conv=notrunc 2>/dev/null; \
	rc=0; $(Z) verify-capsule "$$d/bad.omp" $(X0) || rc=$$?; test "$$rc" = 74; \
	rc=0; $(Z) verify-capsule "$(OMP)" 0xf653d8a80c2712a4 || rc=$$?; test "$$rc" = 76; \
	cp "$(BASE).omev2" "$$d/bad.omev2"; \
	printf '\000' | dd of="$$d/bad.omev2" bs=1 seek=0 conv=notrunc 2>/dev/null; \
	rc=0; $(Z) verify-proofs "$(KERNEL)" "$$d/bad.omev2" $(ROOT) || rc=$$?; test "$$rc" = 74; \
	rc=0; $(Z) verify-proofs "$(KERNEL)" "$(BASE).omev2" 0e5f8907a330a5b56a2769682feff5fe74143b5e6b6d484068762992e58132b1 || rc=$$?; test "$$rc" = 74; \
	rc=0; $(K) --verify-v2 "$(BASE).omev2" --no-axioms --require-root 0e5f8907a330a5b56a2769682feff5fe74143b5e6b6d484068762992e58132b1 || rc=$$?; test "$$rc" = 74; \
	gzip -dc "$(FIXTURE)/../lean-export/PrefixCRC.omev2.gz" > "$$d/standard.omev2"; \
	rc=0; $(K) --verify-v2 "$$d/standard.omev2" --no-axioms --require-root f1dbe633a4effda48e2bc85e3f91c93ce04589e0b6c7975e96d8fc9073a7da9b || rc=$$?; test "$$rc" = 73; \
	rc=0; $(Z) verify-proofs "$(KERNEL)" "$$d/standard.omev2" f1dbe633a4effda48e2bc85e3f91c93ce04589e0b6c7975e96d8fc9073a7da9b || rc=$$?; test "$$rc" = 73; \
	echo OM4D02_POLICY_CONTROLS_PASS; \
	cp "$(PROOF)/evid.manifest" "$$d/changed.manifest"; \
	printf 'x' >> "$$d/changed.manifest"; \
	rc=0; $(Z) derive-evp-manifest omega-principia "$(PROOF)" --check "$$d/changed.manifest" || rc=$$?; test "$$rc" = 68; \
	for q in length row product; do \
	  patch -s -o "$$d/$$q.evp" "$(BASE).evp" < "$(FIXTURE)/mutations/$$q.diff"; \
	  if cmp -s "$$d/$$q.evp" "$(BASE).evp"; then exit 1; fi; \
	  $(S) author "$$d/$$q.evp" "$$d/$$q.omev2"; \
	  $(S) inspect "$$d/$$q.omev2" > "$$d/info"; \
	  root=$$(sed -n 's/.*slab_merkle_root=\([0-9a-f]*\) .*/\1/p' "$$d/info"); \
	  test "$${#root}" = 64; test "$$root" != "$(ROOT)"; \
	  rc=0; $(K) --verify-v2 "$$d/$$q.omev2" --no-axioms --require-root "$$root" || rc=$$?; test "$$rc" = 76; \
	  rc=0; $(Z) verify-proofs "$(KERNEL)" "$$d/$$q.omev2" "$$root" || rc=$$?; test "$$rc" = 76; \
	  echo "false_$$q rejected at its own root ($$root)"; \
	done
	@echo OM4D02_CONTROLS_PASS
