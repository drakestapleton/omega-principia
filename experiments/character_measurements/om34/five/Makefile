# Rebuild five logical implications from the empty Evidentia environment.
# The compiler and kernel are external paths. All problem logic is in Omega.
.DEFAULT_GOAL := check
.NOTPARALLEL:
.PHONY: check replay proofs certify compile examples bind profile
MV ?= $(HOME)/workspace/omega-mv
EV ?= $(HOME)/workspace/omega-evidentia
OMC ?= ./omc
MAC_OMC ?= $(HOME)/.local/bin/omc
ifeq ($(shell uname -s),Darwin)
EV_BIN ?= $(EV)/build/macos
else
EV_BIN ?= $(EV)/build
endif
S := env -i PATH=/usr/bin:/bin "$(EV_BIN)/evidentia_store"
K := env -i PATH=/usr/bin:/bin "$(EV_BIN)/evidentia_kernel_v2" --verify-v2
ROOT := 9cd173f01fb48734ad205423532ad9d39fe2a7faf5e1252cebdac55036383103
SRC := $(EV)/specs/native
BAD := MissingMirror LostUnit UndefinedZero MissingImag MissingScale
TOOLS := endpoint fiveBind
SEED := $(MV)/seed/out/omc
CHECK := $(MV)/seed/ng/om4/cap_check.om
EXEC := $(MV)/seed/ng/om4/cap_exec.om
UNITS := $(addprefix $(D)/,$(TOOLS))
ALL := $(D)/all

check:
	@set -e; mkdir -p build; d=$$(mktemp -d build/five.XXXXXXXX); $(MAKE) --no-print-directory replay D="$$d"
certify:
	@set -e; mkdir -p build; d=$$(mktemp -d build/five.XXXXXXXX); $(MAKE) --no-print-directory proofs D="$$d"

replay: proofs compile examples bind profile
	@echo 'PASS five conditional exercises, controls, proof binding and rational endpoint table'

proofs:
	test -n "$(D)" && test -d "$(D)"
	shasum -a 256 < "$(EV_BIN)/evidentia_store"
	shasum -a 256 < "$(EV_BIN)/evidentia_kernel_v2"
	cat "$(SRC)/induction.evp" "$(SRC)/arithmetic.evp" Five.evp > $(D)/terms
	$(S) author $(D)/terms $(D)/Five.omev2
	$(K) $(D)/Five.omev2 --no-axioms --require-root $(ROOT)
	cmp Five.omev2 $(D)/Five.omev2
	$(S) goals $(D)/Five.omev2 > $(D)/goals
	cmp goals.txt $(D)/goals
	test "$$(grep -c '^goal ' $(D)/goals)" = 54
	grep -E '^goal (Line.finish|Lift.progression|Ratio.sign|Residue.twoSigns|Envelope.witness) ' $(D)/goals
	set -e; for t in $(BAD); do echo "$$t"; $(S) author $$t.evp $(D)/$$t $(D)/Five.omev2; \
	    rc=0; $(K) $(D)/$$t --no-axioms || rc=$$?; test "$$rc" = 76; done
	shasum -a 256 *.evp Five.omev2 goals.txt
	@echo 'PASS 54 theorems including 24 in the shared prelude, five bad terms rejected'

compile:
	test -n "$(D)" && test -d "$(D)"
	shasum -a 256 $(addsuffix .om,$(TOOLS))
ifeq ($(shell uname -s),Darwin)
	@echo 'target a64macos'
	shasum -a 256 < "$(MAC_OMC)"
	test "$$(shasum -a 256 < "$(MAC_OMC)" | cut -d' ' -f1)" = "31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72"
	set -e; for t in $(TOOLS); do \
	    { printf 'target a64macos\n'; cat $$t.om; } > $(D)/$$t.mac.om; \
	    "$(MAC_OMC)" < $(D)/$$t.mac.om > $(D)/$$t; chmod 700 $(D)/$$t; \
	    codesign --force -s - $(D)/$$t; codesign --verify --strict $(D)/$$t; done
else
	@echo 'target Linux ARM64'
	sha256sum < "$(OMC)"
	test "$$(sha256sum < "$(OMC)" | cut -d' ' -f1)" = "34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3"
	set -e; for t in $(TOOLS); do "$(OMC)" < $$t.om > $(D)/$$t; chmod 700 $(D)/$$t; done
endif
	shasum -a 256 $(UNITS)

examples:
	$(D)/endpoint > $(D)/table
	cmp endpoint.tsv $(D)/table
	cat $(D)/table
	$(D)/endpoint 1 1 1 2
	$(D)/endpoint 100000 100000 100000 100000
	set -e; for a in '1 1 1 0' '1 0 1 1' '0 0 1 0'; do \
	    rc=0; $(D)/endpoint $$a || rc=$$?; echo "strict exit $$rc"; test "$$rc" = 65; done
	set -e; for a in '1 1 0 1' '1 1 1 100001' '1 1 1 -1' '1 1 1 .'; do \
	    rc=0; $(D)/endpoint $$a || rc=$$?; echo "bad input exit $$rc"; test "$$rc" = 2; done
	shasum -a 256 endpoint.tsv

bind:
	cat Five.om4cap Five.om4c $(D)/Five.omev2 $(D)/goals Five.evp > $(ALL)
	$(D)/fiveBind < $(ALL)
	sed s/Ratio.zeroByPolicy/Ratio.zeroByPolicX/ Five.evp > $(D)/body
	cat "$(SRC)/induction.evp" "$(SRC)/arithmetic.evp" $(D)/body > $(D)/other-terms
	$(S) author $(D)/other-terms $(D)/other
	$(K) $(D)/other --no-axioms
	test "$$(wc -c < $(D)/other)" = "$$(wc -c < Five.omev2)"
	cat Five.om4cap Five.om4c $(D)/other goals.txt Five.evp > $(D)/swap
	rc=0; $(D)/fiveBind < $(D)/swap || rc=$$?; echo "substitution $$rc"; test "$$rc" = 61
	sed 's/^claim_tier=2/claim_tier=1/' Five.om4cap > $(D)/less
	cat $(D)/less Five.om4c Five.omev2 goals.txt Five.evp > $(D)/change
	rc=0; $(D)/fiveBind < $(D)/change || rc=$$?; echo "text change $$rc"; test "$$rc" = 61
	cp $(ALL) $(D)/extra && printf 'x' >> $(D)/extra
	rc=0; $(D)/fiveBind < $(D)/extra || rc=$$?; echo "extra byte $$rc"; test "$$rc" = 60
	rc=0; $(D)/fiveBind < Five.om4cap || rc=$$?; echo "short read $$rc"; test "$$rc" = 60
	shasum -a 256 Five.om4cap Five.om4c $(ALL) $(D)/other

profile:
ifneq ($(shell uname -s),Darwin)
	test "$$(sha256sum < "$(SEED)" | cut -d' ' -f1)" = "6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173"
	test "$$(sha256sum < "$(CHECK)" | cut -d' ' -f1)" = "fbd271c19c60fd82a5bffc2202e3c90c3dbe5066c309af929a30da2c14169ee1"
	test "$$(sha256sum < "$(EXEC)" | cut -d' ' -f1)" = "21033293151d83c31acfcc131e26c625bd421d698567e415fb6afdbc967ea183"
	"$(SEED)" < "$(CHECK)" > $(D)/cap_check
	"$(SEED)" < "$(EXEC)" > $(D)/cap_exec
	chmod 700 $(D)/cap_check $(D)/cap_exec
	sha256sum $(D)/cap_check $(D)/cap_exec
	$(D)/cap_check --check Five.om4cap
	$(D)/cap_exec --emit-om4c Five.om4cap $(D)/generated
	cmp Five.om4c $(D)/generated
	$(D)/cap_exec --verify-om4c $(D)/generated
	sed 's/^claim_tier=2/claim_tier=3/' Five.om4cap > $(D)/elevated
	rc=0; $(D)/cap_check --check $(D)/elevated || rc=$$?; test "$$rc" = 73
	sed 's/^self_cert=0/self_cert=1/' Five.om4cap > $(D)/circular
	rc=0; $(D)/cap_check --check $(D)/circular || rc=$$?; test "$$rc" = 76
else
	@echo 'Original capsule generator runs on Linux ARM64. Mac checked the exact object and hashes.'
endif
