# The experiment uses two independently pinned Omega seeds. See README.md.
.DEFAULT_GOAL := usage
.NOTPARALLEL:
.PHONY: usage check core compare reject gate stages
usage:
	@echo "See README.md for make mac check or make linux check stages."

MV ?= $(HOME)/workspace/omega-mv
COMMON := $(MV)/seed/build/common.om
W4 := $(MV)/seed/ng/om3/witness.om
CHECK := $(MV)/seed/ng/om4/cap_check.om
EXEC := $(MV)/seed/ng/om4/cap_exec.om
SEED := $(MV)/seed/out/omc
UNITS := tcW4
ROOT := 97d288b3ca36445a05038e514bfda02b699dc4a80edfa6a4deb2acef0648241e
THEOREM := 3021996cdf04039931710e935fce98df519fcf503325fdf5876f95f591b42b59
SHA := 7774da37d1a1484a25a7a56209fac216c6ae8e02f93b7433e530e745ec1044a8
E := ../sm121/build
T := ../sm121/thermal/build/replay
A := build/admission
RX := build/tcW4
PREFIX := ../proofs/Butterfly.evp ../proofs/Cut.evp ../sm121/proofs/Digit.evp ../sm121/thermal/proofs/Thermal.evp
Z := aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as at au av aw ax ay az ba bb bc
STEPS := 0 1 2 3 4 5 6 7 8 9 10 11
THERMAL := $(foreach s,$(STEPS),$(T)/r$(s))
SAMPLES := $(E)/basis $(foreach i,$(Z),$(E)/bin-$(i)) $(THERMAL)
OMC ?= ./omc
MAC_OMC ?= $(HOME)/.local/bin/omc
PIN := 34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3
EV ?= $(HOME)/workspace/omega-evidentia
ifeq ($(shell uname -s),Darwin)
EV_BIN ?= $(EV)/build/macos
else
EV_BIN ?= $(EV)/build
endif
STORE := env -i PATH=/usr/bin:/bin "$(EV_BIN)/evidentia_store"
KERNEL := env -i PATH=/usr/bin:/bin "$(EV_BIN)/evidentia_kernel_v2" --verify-v2
.PHONY: mac linux one-mac one-linux prepare certify proof

build:
	mkdir -p build

mac: prepare
	@echo "target a64macos"
	shasum -a 256 < "$(MAC_OMC)"
	$(foreach u,$(UNITS),$(MAKE) --no-print-directory one-mac UNIT=$(u) && ) true

one-mac:
	{ printf 'target a64macos\n'; cat build/$(UNIT).om; } > build/$(UNIT).mac
	"$(MAC_OMC)" < build/$(UNIT).mac > build/$(UNIT).new
	chmod 700 build/$(UNIT).new
	codesign --force -s - build/$(UNIT).new
	mv build/$(UNIT).new build/$(UNIT)
	codesign --verify --strict build/$(UNIT)
	shasum -a 256 build/$(UNIT).mac build/$(UNIT)

linux: prepare
	@echo "target Linux ARM64"
	sha256sum < "$(OMC)"
	test "$$(sha256sum < "$(OMC)" | cut -d' ' -f1)" = "$(PIN)"
	$(foreach u,$(UNITS),$(MAKE) --no-print-directory one-linux UNIT=$(u) && ) true

one-linux:
	"$(OMC)" < build/$(UNIT).om > build/$(UNIT).new
	chmod 700 build/$(UNIT).new
	mv build/$(UNIT).new build/$(UNIT)
	sha256sum build/$(UNIT)

certify: | build
	@dir=$$(mktemp -d build/cert.XXXXXXXX) && $(MAKE) --no-print-directory proof CERT="$$dir"

core: | build
	test "$$(shasum -a 256 < "$(COMMON)" | cut -d' ' -f1)" = "ef2665934ceda5c0f0e46b0837b69fb16e05d51d32f4f33bff38f6ba11618ead"
	test "$$(shasum -a 256 < "$(W4)" | cut -d' ' -f1)" = "20677ccd9cfeeb1c7c3f25c19d9e03781b4813bda4c6bfe59211a3c3b300334f"

# Select the original SHA stream and W4 routines from the pinned sources.
# This allows the same assembly to run without Linux-only file operations.
prepare: core
	sed -n '1,2p;7p;14p;20p;37p;42,49p' "$(COMMON)" > build/tcW4.om
	sed -n '96,98p' "$(W4)" >> build/tcW4.om
	cat header.om >> build/tcW4.om
	sed -n '388,488p;495,515p;537,569p' "$(COMMON)" >> build/tcW4.om
	sed -n '185,214p' "$(W4)" >> build/tcW4.om
	cat receiver.om >> build/tcW4.om
	shasum -a 256 build/tcW4.om

proof:
	test -n "$(CERT)"
	cat "$(EV)/specs/native/induction.evp" "$(EV)/specs/native/arithmetic.evp" $(PREFIX) proofs/Channels.evp > $(CERT)/src
	$(STORE) author $(CERT)/src $(CERT)/Channels.omev2
	cmp $(CERT)/Channels.omev2 proofs/Channels.omev2
	$(KERNEL) $(CERT)/Channels.omev2 --no-axioms --require-root $(ROOT)
	$(STORE) goals $(CERT)/Channels.omev2 > $(CERT)/goals.txt
	cmp $(CERT)/goals.txt proofs/goals.txt
	grep -Fx 'goal Channels.addTotal $(THEOREM)' $(CERT)/goals.txt
	$(STORE) author proofs/Loss.evp $(CERT)/negative $(CERT)/Channels.omev2
	$(KERNEL) $(CERT)/negative --no-axioms; test $$? = 76
	@echo 'PASS native proof and rejection of the dropped truncation channel'

gate: certify
	cat Channels.om4cap Channels.om4c proofs/Channels.omev2 > $(A)
	$(RX) A < $(A)
	cat Samples.om4cap $(T)/grids.tsv | $(RX) E
	{ cat Samples.om4cap; sed '1s/^0/1/' $(T)/grids.tsv; } | $(RX) E >/dev/null; test $$? = 61
	shasum -a 256 Channels.om4cap Channels.om4c proofs/Channels.omev2 $(A)

check: gate compare reject

compare:
	@set -e; for i in $(SAMPLES); do printf '%s\tverdict=NOT_RUN\t' "$$i"; cat $(A) "$$i.input" "$$i.raw" | $(RX) R; done > build/witness.tsv
	cmp build/witness.tsv evidence/witness.tsv
	@set -e; for i in $(THERMAL); do cat $(A) "$$i.input" "$$i.raw" | $(RX) H; done > build/balance.tsv
	cmp build/balance.tsv evidence/balance.tsv
	wc -l build/witness.tsv build/balance.tsv
	shasum -a 256 build/witness.tsv build/balance.tsv
	@sed -n '270p;282p' build/balance.tsv
	@echo 'PASS every plane and every output word of 42 public packets, plus signed masses of 288 samples'

reject:
	sed 's/^claim_tier=2/claim_tier=1/' Channels.om4cap > build/wrong-spec
	cat build/wrong-spec Channels.om4c proofs/Channels.omev2 | $(RX) A >/dev/null; test $$? = 61
	cp Channels.om4c build/other.om4c
	printf '\000' | dd of=build/other.om4c bs=1 seek=40 conv=notrunc 2>/dev/null
	cat Channels.om4cap build/other.om4c proofs/Channels.omev2 | $(RX) A >/dev/null; test $$? = 61
	cp proofs/Channels.omev2 build/other.omev2
	printf '\000' | dd of=build/other.omev2 bs=1 seek=0 conv=notrunc 2>/dev/null
	cat Channels.om4cap Channels.om4c build/other.omev2 | $(RX) A >/dev/null; test $$? = 61
	{ cat $(A); printf X; } | $(RX) A >/dev/null; test $$? = 65
	head -c 180 $(A) | $(RX) A >/dev/null; test $$? = 65
	cat $(A) $(E)/basis.input $(E)/basis.raw | $(RX) H >/dev/null; test $$? = 83
	cat $(A) $(T)/r0.input $(T)/bad | $(RX) R >/dev/null; test $$? = 94
	cat $(A) $(T)/r1.input $(T)/r0.raw | $(RX) R >/dev/null; test $$? = 94
	cat $(A) $(E)/mutant $(E)/basis $(E)/basis.raw | $(RX) R >/dev/null; test $$? = 61
	cat $(A) $(E)/code $(E)/wide $(E)/basis.raw | $(RX) R >/dev/null; test $$? = 65
	@echo 'PASS changed specification, proof, capsule, size, domain, reply, code and range controls'

# Linux AArch64. The stock OM-4 encoder lowers W4 addition only.
# Sample measurements stay in the separately admitted empirical file.
stages: core gate
	test "$$(sha256sum < "$(SEED)" | cut -d' ' -f1)" = "6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173"
	test "$$(sha256sum < "$(CHECK)" | cut -d' ' -f1)" = "fbd271c19c60fd82a5bffc2202e3c90c3dbe5066c309af929a30da2c14169ee1"
	test "$$(sha256sum < "$(EXEC)" | cut -d' ' -f1)" = "21033293151d83c31acfcc131e26c625bd421d698567e415fb6afdbc967ea183"
	"$(SEED)" < "$(W4)" > build/witness
	"$(SEED)" < "$(CHECK)" > build/cap_check
	"$(SEED)" < "$(EXEC)" > build/cap_exec
	chmod 700 build/witness build/cap_check build/cap_exec
	sha256sum build/witness build/cap_check build/cap_exec
	build/witness --selftest
	build/witness --emit-omwn build/standard.omwn
	build/witness --verify-omwn build/standard.omwn
	build/witness --neg-overflow; test $$? = 75
	build/witness --neg-overflow --adapter-loom; test $$? = 66
	build/witness --neg-observer; test $$? = 76
	build/witness --neg-tamper; test $$? = 61
	build/witness --neg-reassoc; test $$? = 78
	build/cap_check --selftest
	build/cap_check --check Channels.om4cap
	build/cap_check --check Samples.om4cap
	sed 's/^claim_tier=1/claim_tier=2/' Samples.om4cap > build/promote
	build/cap_check --check build/promote; test $$? = 73
	sed 's/claimed_hi=288/claimed_hi=289/;s/^claimed_domain_hi=288/claimed_domain_hi=289/' Samples.om4cap > build/extend
	build/cap_check --check build/extend; test $$? = 74
	sed 's/^parent_retention_bits=3/parent_retention_bits=2/;s/^cand_retention_bits=3/cand_retention_bits=1/' Channels.om4cap > build/swap
	build/cap_check --check build/swap; test $$? = 73
	sed 's/^self_cert=0/self_cert=1/' Channels.om4cap > build/self
	build/cap_check --check build/self; test $$? = 76
	sed '/^io_types=/d' Samples.om4cap > build/incomplete
	build/cap_check --check build/incomplete; test $$? = 72
	build/cap_exec --selftest
	build/cap_exec --emit-om4c Channels.om4cap build/Channels.om4c
	build/cap_exec --verify-om4c build/Channels.om4c
	cmp Channels.om4c build/Channels.om4c
	cp build/Channels.om4c build/damaged
	printf '\000' | dd of=build/damaged bs=1 seek=40 conv=notrunc 2>/dev/null
	build/cap_exec --verify-om4c build/damaged; test $$? = 61
	build/cap_exec --lower-om2 Channels.om4cap build/add.om
	"$(SEED)" < build/add.om > build/add
	chmod 700 build/add
	sha256sum build/add.om build/add
	build/add
	@echo 'PASS standard witness checks, both claim levels, all four OM-4 laws, schema, binary and W4 example'

# A digest can be nonzero yet refer to the wrong proof. Rebuild a structurally
# valid capsule with a different digest and require refusal by our receiver.
	sed 's/$(SHA)/68d97f23e300e044be94929bb91065e07855dcaadf7148f3b8ea1b2bf32da4f4/' Channels.om4cap > build/other-spec
	build/cap_check --check build/other-spec
	build/cap_exec --emit-om4c build/other-spec build/wrong-proof.om4c
	build/cap_exec --verify-om4c build/wrong-proof.om4c
	cat build/other-spec build/wrong-proof.om4c proofs/Channels.omev2 | $(RX) A >/dev/null; test $$? = 61
	@echo 'PASS incorrect proof identity rejected after transport checks'
