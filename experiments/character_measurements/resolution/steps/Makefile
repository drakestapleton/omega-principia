# Host operations only. Omega computes predictions, keys, plots and proof terms.
.DEFAULT_GOAL := check
.NOTPARALLEL:
.PHONY: check replay inspect proof quick entire prepare assemble compile audit
.PHONY: verify scores diagnostics bind negative profile regenerate
D ?=
MV ?= $(HOME)/workspace/omega-mv
EV ?= $(HOME)/workspace/omega-evidentia
OMC ?= ./omc
MAC_OMC ?= $(HOME)/.local/bin/omc
INSPECTOR ?= omega-inspector
ifeq ($(shell uname -s),Darwin)
LIMIT ?= $(if $(shell command -v timeout),timeout -k 3 115,)
else
LIMIT ?= timeout -k 3 115
endif
P ?=
LEGACY := ../../evidence/waves
SEED := $(MV)/seed/out/omc
CAPCHECK := $(MV)/seed/ng/om4/cap_check.om
CAPEXEC := $(MV)/seed/ng/om4/cap_exec.om
ifeq ($(shell uname -s),Darwin)
EV_BIN ?= $(EV)/build/macos
else
EV_BIN ?= $(EV)/build
endif
STORE := $(LIMIT) env -i PATH=/usr/bin:/bin "$(EV_BIN)/evidentia_store"
KERNEL := $(LIMIT) env -i PATH=/usr/bin:/bin "$(EV_BIN)/evidentia_kernel_v2" --verify-v2
ROOT := a65ac62b5b02459dd29fd9bb0a7c371ce059afaa7fc5a88fbf708eddb8e81d7d
UNITS := expand steps audit record local emit seal picture
R := $(D)/rows
BATCH := 15 16 17 18 19 20
E := ../evidence
PROOF := Steps.om4cap Steps.om4c $(D)/Steps.omev2 $(D)/goals proofs/Carry.evp $(D)/Replay.evp
OBS := Recovery.om4cap Recovery.om4c $(R)/outcomes.tsv PLAN.md
MODE_check := quick
MODE_replay := entire
MODE_inspect := audit
MODE_proof := verify

check replay inspect proof:
	@set -e; mkdir -p build ../build; d=$$(mktemp -d build/run.XXXXXXXX); \
	  p=$$(mktemp -d ../build/steps.XXXXXXXX); echo "Directory $$d"; \
	  $(MAKE) --no-print-directory $(MODE_$@) D="$$d" P="$$p"

quick: bind negative profile
	@echo 'PASS saved scores, keys, measurements, paired outcomes, arithmetic, OM-4 and counterexamples'
entire: quick regenerate
	@echo 'PASS all extension blocks and all seven readings in both orders. CPU only.'

prepare:
	test -d "$(D)" && test -d "$(P)"
	mkdir -p $(R)
	@tail -n +2 plan.pin | shasum -a 256 -c -
	@$(MAKE) --no-print-directory -C .. assemble D="$(abspath $(P))" MV="$(abspath $(MV))"

# Reuse the verified parent units. Check each assembled source and both frozen
# forecasts before invoking either of the programs that generate arithmetic keys.
assemble: prepare
	@set -e; sed 's/15552/20672/g; s/15551/20671/g; s/not le scale 2\.0f64/not le scale 3.0f64/; s/dimensions 2 15488/dimensions 2 20608/; s/dimensions 3 15$$/dimensions 3 20/; s/if lt chunk 10$$/if lt chunk 15/' "$(P)/extend.om" > $(D)/expand.om
	@set -e; { sed -n '1,17p' "$(P)/neighbors.om" |sed 's/15552/20672/'; sed -n '1,12p' steps.om; sed -n '27,/^fn observeOne /{ /^fn observeOne /!p; }' "$(P)/neighbors.om" | sed 's/not le scale 2\.0f64/not le scale 3.0f64/'; sed -n '13,$$p' steps.om; } >$(D)/steps.om
	@set -e; { sed -n '1,24p' "$(P)/study.om" |sed 's/global primes ulong 15489/global primes ulong 20609/;s/global fact ulong 15489/global fact ulong 20609/;s/global metric long 77445/global metric long 150000/;s/global maxima ulong 15/global maxima ulong 35/'; printf '%s\n' 'text contrast "method\tcount\tmax_abs_difference\tfirst_max_n\tchanged_decisions\tfirst_change\tchanged_scores"'; sed -n '25,410p;411,453p;500,520p' "$(P)/study.om" |sed 's/2097152/8388608/g;s/for i ulong 124$$/for i ulong 150/;s/bound 15487/bound 20607/g;s/bound 7744/bound 10304/g;s/bound 13$$/bound 15/'; cat audit.om; } >$(D)/audit.om
	@set -e; { sed -n '1,34p' $(D)/audit.om; sed -n '1,13p' record.om; sed -n '35,97p' $(D)/audit.om; sed -n '100,161p;301,330p;339,345p' $(D)/steps.om; sed -n '98,378p;479,492p;542,551p' $(D)/audit.om; sed -n '14,$$p' record.om; } >$(D)/record.om
	@set -e; { sed -n '1,/^fn loadInput /{ /^fn loadInput /!p; }' $(D)/record.om; sed -n '1,6p' local.om; sed -n '/^fn loadInput /,/^fn includeError /{ /^fn includeError /!p; }' $(D)/record.om; sed -n '7,$$p' local.om; } > $(D)/local.om
	@set -e; { sed -n '1,8p;34p' $(D)/audit.om; sed -n '1,/^fn token /{ /^fn token /!p; }' emit.om; sed -n '36,54p;98,138p;147,179p;213,228p' $(D)/audit.om; sed -n '/^fn token /,$$p' emit.om; } >$(D)/emit.om
	@set -e; { sed -n '1,14p' "$(P)/bind.om"; cat pins.om; sed -n '29,270{s/while gt left 0 bound 2$$/while gt left 0 bound 12/;p;}' "$(P)/bind.om"; cat seal.om; } > $(D)/seal.om
	@set -e; { sed -n '1,54p' $(D)/local.om; sed -n '1,/^fn errorBar /{ /^fn errorBar /!p; }' picture.om; sed -n '55,/^fn spanTest /{ /^fn spanTest /!p; }' $(D)/local.om; sed -n '/^fn html /,/^fn parseTables /{ /^fn parseTables /!p; }' "$(P)/view.om"; sed -n '/^fn errorBar /,$$p' picture.om; } > $(D)/picture.om
	cd $(D) && shasum -a 256 -c ../../assembled.sha256
	@set -e; for host in Linux Apple; do \
	  tail -n +2 logs/$$host-frozen.pin | sed 's|  build/|  $(D)/|' | shasum -a 256 -c -; done

audit: assemble
	@set -e; for u in $(UNITS); do echo "$$u"; $(LIMIT) "$(INSPECTOR)" scan $(D)/$$u.om --strict --json; done

compile: assemble
ifeq ($(shell uname -s),Darwin)
	@echo 'target a64macos'
	@shasum -a 256 < "$(MAC_OMC)"
	@test "$$(shasum -a 256 < "$(MAC_OMC)" | cut -d' ' -f1)" = 31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72
	@set -e; for t in $(UNITS); do \
	  { printf 'target a64macos\n'; cat $(D)/$$t.om; } > $(D)/$$t.mac.om; \
	  $(LIMIT) "$(MAC_OMC)" < $(D)/$$t.mac.om > $(D)/$$t; chmod 700 $(D)/$$t; \
	  codesign --force -s - $(D)/$$t; codesign --verify --strict $(D)/$$t; done
else
	@echo 'target Linux ARM64'
	@sha256sum < "$(OMC)"
	@test "$$(sha256sum < "$(OMC)" | cut -d' ' -f1)" = 34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3
	@set -e; for t in $(UNITS); do \
	  $(LIMIT) "$(OMC)" < $(D)/$$t.om > $(D)/$$t; chmod 700 $(D)/$$t; done
	@cd $(D) && sha256sum -c ../../linux.sha256
endif
	@cd $(D) && shasum -a 256 $(UNITS)

scores: compile
	cat $(LEGACY)/search.tsv $(E)/heights.tsv > $(D)/all
	head -n 32768 $(D)/all > $(R)/search
	test "$$(shasum -a 256 < $(R)/search | cut -d' ' -f1)" = c95f98c36e707d8de28a7644c425bb1c5129b91a1de234654e0c0907aafd9181
	cat $(E)/window.tsv $(E)/E.tsv > $(R)/short
	cat $(R)/short evidence/E-new.tsv > $(R)/raw
	cat $(E)/reverse.tsv $(E)/F.tsv evidence/F-new.tsv > $(R)/other
	@test "$$(shasum -a 256 < $(R)/raw | cut -d' ' -f1)" = 7728214101573b970be0b1f6d0845832a32865cc3bba1269e834f1e5f4b8697e
	@test "$$(shasum -a 256 < $(R)/other | cut -d' ' -f1)" = 7cba898a942c1d62ac5a3c7689c45ac505f35b923929494ce52a7cd57767125d
	cut -f1,2,4 $(E)/local-P.tsv > $(D)/prior
	cut -f1,2,3 evidence/original.tsv | cmp - $(D)/prior
	cut -f1,6 $(R)/raw > $(D)/observed
	cut -f1,2 evidence/P.tsv | cmp - $(D)/observed
	@cat $(R)/raw $(R)/other | $(LIMIT) $(D)/audit A > $(R)/raw-comparison.tsv
	@cat evidence/P.tsv evidence/R.tsv | $(LIMIT) $(D)/audit H > $(R)/order.tsv
	@{ cat evidence/P.tsv; head -n 15359 evidence/original.tsv; } | $(LIMIT) $(D)/audit D > $(R)/context.tsv
	@$(LIMIT) $(D)/audit T > $(R)/trial
	@$(LIMIT) $(D)/audit S > $(R)/sieve
	cmp $(R)/trial $(R)/sieve
	cat $(LEGACY)/labels.tsv $(E)/labels-more.tsv > $(R)/old
	cat $(R)/old evidence/keys.tsv | cmp - $(R)/trial
	@cat evidence/original.tsv $(R)/old | $(LIMIT) $(D)/audit O > $(R)/prefix.tsv
	@cat evidence/P.tsv $(R)/trial | $(LIMIT) $(D)/audit G > $(R)/outcomes.tsv
	@set -e; for f in raw-comparison order context prefix outcomes; do cmp $(R)/$$f.tsv evidence/$$f.tsv; done

diagnostics: scores
	cat $(R)/raw evidence/P.tsv $(R)/trial > $(D)/summary
	@$(LIMIT) $(D)/record F < $(D)/summary > $(R)/failures.tsv
	@$(LIMIT) $(D)/record M < $(D)/summary > $(R)/changes.tsv
	@$(LIMIT) $(D)/record Y < $(D)/summary > $(R)/examples.tsv
	@$(LIMIT) $(D)/record B < $(D)/summary > $(R)/echo.tsv
	@$(LIMIT) $(D)/local C < $(D)/summary > $(R)/counterexample.tsv
	@$(LIMIT) $(D)/local L < $(D)/summary > $(R)/radius.tsv
	@$(LIMIT) $(D)/local F < $(D)/summary > $(R)/incidence.tsv
	@set -e; for f in failures changes examples echo counterexample radius incidence; do cmp $(R)/$$f.tsv evidence/$$f.tsv; done
	cat $(R)/counterexample.tsv $(R)/radius.tsv $(R)/incidence.tsv $(R)/changes.tsv > $(D)/facts
	@$(LIMIT) $(D)/picture H < $(D)/summary > $(D)/gallery
	@test "$$(shasum -a 256 < $(D)/gallery | cut -d' ' -f1)" = b9d00904adee2075c09ba55ae4de7dc69706c40f46a0a39123c46fb0206a6c5d
	cat view/start.html $(D)/gallery view/end.html > $(D)/reading.html
	@shasum -a 256 $(D)/reading.html $(R)/outcomes.tsv $(D)/facts

verify: diagnostics
	@shasum -a 256 < "$(EV_BIN)/evidentia_store"
	@shasum -a 256 < "$(EV_BIN)/evidentia_kernel_v2"
	@test "$$(shasum -a 256 < "$(EV)/specs/native/induction.evp" | cut -d' ' -f1)" = ab7d685d5b12ed88f57867b5562a8da31d7a8074da117dd634a582273a5a7009
	@test "$$(shasum -a 256 < "$(EV)/specs/native/arithmetic.evp" | cut -d' ' -f1)" = 65aef100cb242fa8ae9fec2dafc44ec418926ca8982005af8cb47aa9649aa8c3
	@$(LIMIT) $(D)/emit W < $(D)/facts > $(D)/Replay.evp
	cmp $(D)/Replay.evp proofs/Replay.evp
	@$(LIMIT) $(D)/emit X > $(D)/BadCarry.evp
	cmp $(D)/BadCarry.evp proofs/BadCarry.evp
	@cat "$(EV)/specs/native/induction.evp" "$(EV)/specs/native/arithmetic.evp" proofs/Carry.evp $(D)/Replay.evp > $(D)/terms
	@$(STORE) author $(D)/terms $(D)/Steps.omev2
	@$(KERNEL) $(D)/Steps.omev2 --no-axioms --require-root $(ROOT)
	cmp $(D)/Steps.omev2 proofs/Steps.omev2
	@$(STORE) goals $(D)/Steps.omev2 > $(D)/goals
	cmp $(D)/goals proofs/goals.txt
	test "$$(grep -c '^goal ' $(D)/goals)" = 46
	@$(LIMIT) $(D)/emit T > $(D)/test.evp
	@$(STORE) author $(D)/test.evp $(D)/test.obj $(D)/Steps.omev2
	@$(KERNEL) $(D)/test.obj --no-axioms
	@set -e; for t in BadWeight BadCarry BadHalf; do \
	  $(STORE) author proofs/$$t.evp $(D)/$$t.obj $(D)/Steps.omev2; \
	  rc=0; $(KERNEL) $(D)/$$t.obj --no-axioms || rc=$$?; \
	  echo "$$t exit=$$rc"; test "$$rc" = 76; done

bind: verify
	cat logs/Linux-frozen.pin logs/Apple-frozen.pin > $(D)/frozen
	cat $(PROOF) $(OBS) $(D)/facts $(D)/frozen > $(D)/stream
	@$(LIMIT) $(D)/seal < $(D)/stream
	@shasum -a 256 $(D)/stream

# Require the exact negative control code. A timeout or a crash also fails the test.
define reject
@set -e; rc=0; $(2) > $(D)/out 2>&1 || rc=$$?; echo "$(1) exit=$$rc"; test "$$rc" = "$(3)"
endef

negative: bind
	@$(LIMIT) $(D)/steps T > $(D)/out
	@printf '1\t2500000000\t5000000000\n' | cmp - $(D)/out
	$(call reject,diagonal,$(LIMIT) $(D)/steps X,88)
	@{ echo 14; cat $(R)/search; } > $(D)/bad
	$(call reject,before range,$(LIMIT) $(D)/expand E < $(D)/bad,66)
	@{ echo 21; cat $(R)/search; } > $(D)/bad
	$(call reject,after range,$(LIMIT) $(D)/expand E < $(D)/bad,65)
	@sed '1s/693147219/0/' evidence/R.tsv > $(D)/bad
	$(call reject,changed prediction,cat evidence/P.tsv $(D)/bad | $(LIMIT) $(D)/audit H,89)
	@sed '1s/693147181/693147182/' $(R)/trial > $(D)/bad
	$(call reject,changed key,cat evidence/P.tsv $(D)/bad | $(LIMIT) $(D)/audit G,84)
	$(call reject,wrong key,cat $(R)/raw evidence/P.tsv $(D)/bad | $(LIMIT) $(D)/record B,84)
	$(call reject,missing key,$(LIMIT) $(D)/audit G < evidence/P.tsv,65)
	@sed '1s/693147198/693147199/' $(R)/raw > $(D)/bad
	$(call reject,changed sum,cat $(D)/bad $(R)/other | $(LIMIT) $(D)/audit A,86)
	@sed '1s/693147198/693147199/' evidence/P.tsv > $(D)/bad
	$(call reject,wrong raw,cat $(R)/raw $(D)/bad $(R)/trial | $(LIMIT) $(D)/record Y,86)
	$(call reject,reversed comparison,$(LIMIT) $(D)/local X < $(D)/summary,88)
	@sed '/^19683[[:space:]]/s/114925/114924/' evidence/P.tsv > $(D)/bad
	$(call reject,wrong chart input,cat $(R)/raw $(D)/bad $(R)/trial | $(LIMIT) $(D)/picture H,88)
	$(call reject,unknown chart,$(LIMIT) $(D)/picture X < $(D)/summary,64)
	@sed '2s/16125293/16125294/' $(D)/facts > $(D)/bad
	$(call reject,wrong margin,$(LIMIT) $(D)/emit W < $(D)/bad,88)
	$(call reject,changed facts,cat $(PROOF) $(OBS) $(D)/bad $(D)/frozen | $(LIMIT) $(D)/seal,61)
	$(call reject,mismatched capsule,cat Steps.om4cap Recovery.om4c | $(LIMIT) $(D)/seal,61)
	@cat Steps.om4cap Steps.om4c $(D)/Steps.omev2 $(D)/goals proofs/Carry.evp proofs/BadWeight.evp $(D)/Replay.evp > $(D)/bad
	$(call reject,changed proof terms,$(LIMIT) $(D)/seal < $(D)/bad,61)
	@cat $(PROOF) Recovery.om4cap Recovery.om4c evidence/P.tsv > $(D)/bad
	$(call reject,substituted table,$(LIMIT) $(D)/seal < $(D)/bad,61)
	$(call reject,truncated stream,cat $(PROOF) | $(LIMIT) $(D)/seal,60)
	$(call reject,overlong stream,cat $(D)/stream PLAN.md | $(LIMIT) $(D)/seal,60)

profile: prepare
ifneq ($(shell uname -s),Darwin)
	@test "$$(sha256sum < "$(SEED)" | cut -d' ' -f1)" = 6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173
	@test "$$(sha256sum < "$(CAPCHECK)" | cut -d' ' -f1)" = fbd271c19c60fd82a5bffc2202e3c90c3dbe5066c309af929a30da2c14169ee1
	@test "$$(sha256sum < "$(CAPEXEC)" | cut -d' ' -f1)" = 21033293151d83c31acfcc131e26c625bd421d698567e415fb6afdbc967ea183
	@$(LIMIT) "$(SEED)" < "$(CAPCHECK)" > $(D)/cap_check
	@$(LIMIT) "$(SEED)" < "$(CAPEXEC)" > $(D)/cap_exec
	chmod 700 $(D)/cap_check $(D)/cap_exec
	@set -e; for n in Steps Recovery; do \
	  $(LIMIT) $(D)/cap_check --check $$n.om4cap; \
	  $(LIMIT) $(D)/cap_exec --emit-om4c $$n.om4cap $(D)/$$n.om4c; \
	  $(LIMIT) $(D)/cap_exec --verify-om4c $(D)/$$n.om4c; cmp $(D)/$$n.om4c $$n.om4c; done
	@sed 's/^claim_tier=1/claim_tier=2/' Recovery.om4cap > $(D)/bad
	$(call reject,promoted results,$(LIMIT) $(D)/cap_check --check $(D)/bad,73)
	@sed 's/^self_cert=0/self_cert=1/' Steps.om4cap > $(D)/bad
	$(call reject,circular certificate,$(LIMIT) $(D)/cap_check --check $(D)/bad,76)
	@sed 's/claimed_hi=20480/claimed_hi=20481/;s/^claimed_domain_hi=20480/claimed_domain_hi=20481/' Recovery.om4cap > $(D)/bad
	$(call reject,extended claim,$(LIMIT) $(D)/cap_check --check $(D)/bad,74)
else
	@echo 'Apple verifies both exact capsule objects. The original profile encoder runs on Linux ARM64.'
endif

# Use heights only for expansion, then supply only observations to the decoder.
regenerate: scores
	@set -e; for m in E F; do \
	  for b in $(BATCH); do echo "Block $$b, mode $$m"; \
	    { echo "$$b"; cat $(R)/search; } | $(LIMIT) $(D)/expand $$m > $(D)/chunk$$b; done; \
	  cat $(addprefix $(D)/chunk,$(BATCH)) > $(D)/wide; \
	  tail -n 128 $(E)/$$m.tsv > $(D)/overlap; head -n 128 $(D)/wide | cmp - $(D)/overlap; \
	  tail -n +129 $(D)/wide > $(R)/$$m-new.tsv; cmp $(R)/$$m-new.tsv evidence/$$m-new.tsv; done
	cat $(R)/short $(R)/E-new.tsv > $(D)/renewed
	cmp $(D)/renewed $(R)/raw
	@echo "Original endpoint"
	@$(LIMIT) $(D)/steps O < $(R)/short > $(R)/original.tsv
	cmp $(R)/original.tsv evidence/original.tsv
	@set -e; for m in P R; do echo "Extended endpoint, mode $$m"; \
	  $(LIMIT) $(D)/steps $$m < $(D)/renewed > $(R)/$$m.tsv; cmp $(R)/$$m.tsv evidence/$$m.tsv; done
	@cd $(R) && shasum -a 256 E-new.tsv F-new.tsv original.tsv P.tsv R.tsv
