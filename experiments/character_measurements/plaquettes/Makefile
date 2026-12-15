# CPU replay. No target in this file can open or submit to a physical device.
.DEFAULT_GOAL := check
.NOTPARALLEL:
# GNU make 3.81 on macOS ignores .SHELLFLAGS.
SHELL := /bin/bash -eo pipefail
.SHELLFLAGS := -eo pipefail -c
.PHONY: check replay proof inspect programs assemble compile audit certify profiles
.PHONY: run inputs first current score matrix display bind reject packet final
BASE ?= ..
MV ?= $(HOME)/workspace/omega-mv
EV ?= $(HOME)/workspace/omega-evidentia
OMC ?= ./omc
MAC_OMC ?= $(HOME)/.local/bin/omc
INSPECTOR ?= $(HOME)/.local/bin/omega-inspector
LIMIT ?= timeout -k 3 90
D ?=
SEED := $(MV)/seed/out/omc
COMMON := $(MV)/seed/build/common.om
W4 := $(MV)/seed/ng/om3/witness.om
SHA := $(BASE)/om34/five/fiveBind.om
BIND := $(BASE)/resolution/bind.om
READ := $(BASE)/sm121/tcZeta.om
LOCAL := Samples Signals Recover Grade Matrix Mass Bounds Panel
UNITS := $(LOCAL) Original Attach
REUSED := tcDry tcPacket tcEmit tcW4 characters
ifeq ($(shell uname -s),Darwin)
EV_BIN ?= $(EV)/build/macos
else
EV_BIN ?= $(EV)/build
endif
STORE := $(LIMIT) env -i PATH=/usr/bin:/bin "$(EV_BIN)/evidentia_store"
KERNEL := $(LIMIT) env -i PATH=/usr/bin:/bin "$(EV_BIN)/evidentia_kernel_v2" --verify-v2
ROOT := b4bf84699e2c5ffbfa4697f608fbce81bc042e0da3e263c458f01e388ad068cc
TO_check := final
TO_replay := final
TO_inspect := audit
TO_proof := certify
F := $(D)/$(NAME)

check replay inspect proof:
	@mkdir -p build
	@d=$$(mktemp -d build/run.XXXXXXXX); echo "Directory $$d"; \
	  $(MAKE) --no-print-directory $(TO_$@) D="$$d"

programs:
	@case "$$-" in *e*) ;; *) echo "missing errexit"; exit 1;; esac; shopt -qo pipefail
	@test -n "$(D)" && test -d "$(D)" && test "$(D)" != build
	@(cd "$(BASE)" && shasum -a256 -c -) < parent.sha256
	@test "$$(shasum -a256 < "$(COMMON)"|cut -d' ' -f1)" = ef2665934ceda5c0f0e46b0837b69fb16e05d51d32f4f33bff38f6ba11618ead
	@test "$$(shasum -a256 < "$(W4)"|cut -d' ' -f1)" = 20677ccd9cfeeb1c7c3f25c19d9e03781b4813bda4c6bfe59211a3c3b300334f
	@sed -n '2p' plan.pin | shasum -a256 -c -
	@sed -n '3,$$p' plan.pin | (cd "$(BASE)" && shasum -a256 -c -)
	@for p in trace.pin radix.pin; do sed -n '2p' "$$p"|shasum -a256 -c -; done

assemble: programs
	@for n in $(LOCAL); do \
	  { sed -n '1,2p;5,9p' "$(READ)"; \
	    for f in common.om $$n.om; do sed -n '/^fn /q;p' "$$f"; done; \
	    sed -n '108,246p' "$(READ)"; sed -n '/^fn /,$$p' common.om; \
	    sed -n '/^fn /,$$p' "$$n.om"; } >"$(D)/$$n.om"; done
	@sed 's/^const RAD ulong 131071$$/const RAD ulong 131072/' $(D)/Signals.om >$(D)/Original.om
	@{ sed -n '1,14p' "$(SHA)";sed -n '/^fn main /q;p' Attach.om; \
	  sed -n '23,199p' "$(SHA)";sed -n '17,79{s/while gt left 0 bound 2$$/while gt left 0 bound 6/;p;}' "$(BIND)"; \
	  sed -n '/^fn main /,$$p' Attach.om; } >$(D)/Attach.om
	@cat $(BASE)/sm121/matrix.om $(BASE)/sm121/dry.om >$(D)/tcDry.om
	@cp $(BASE)/sm121/tcPacket.om $(BASE)/sm121/tcEmit.om $(BASE)/characters.om $(D)/
	@{ sed -n '1,2p;7p;14p;20p;37p;42,49p' "$(COMMON)";sed -n '96,98p' "$(W4)"; \
	  cat $(BASE)/om34/header.om; sed -n '388,488p;495,515p;537,569p' "$(COMMON)"; \
	  sed -n '185,214p' "$(W4)";cat $(BASE)/om34/receiver.om; } >$(D)/tcW4.om
	@(cd $(D) && shasum -a256 -c -) < assembled.sha256

audit: assemble
	@for n in $(UNITS) $(REUSED);do echo "Inspect $$n"; "$(INSPECTOR)" scan "$(D)/$$n.om" --strict --json;done

compile: assemble
ifeq ($(shell uname -s),Darwin)
	@echo "a64macos";shasum -a256 <"$(MAC_OMC)"
	@test "$$(shasum -a256 <"$(MAC_OMC)"|cut -d' ' -f1)" = 31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72
	@for n in $(UNITS) $(REUSED); do \
	  { printf 'target a64macos\n'; cat $(D)/$$n.om; } >$(D)/$$n.mac; \
	  $(LIMIT) "$(MAC_OMC)" <$(D)/$$n.mac >$(D)/$$n.new; chmod 700 $(D)/$$n.new; \
	  codesign --force -s - $(D)/$$n.new; codesign --verify --strict $(D)/$$n.new;mv $(D)/$$n.new $(D)/$$n; \
	  shasum -a256 $(D)/$$n.mac $(D)/$$n; done
else
	@echo "Linux ARM64";sha256sum <"$(OMC)"
	@test "$$(sha256sum <"$(OMC)"|cut -d' ' -f1)" = 34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3
	@for n in $(UNITS) $(REUSED); do $(LIMIT) "$(OMC)" <$(D)/$$n.om >$(D)/$$n;chmod 700 $(D)/$$n;sha256sum $(D)/$$n;done
	@(cd $(D) && sha256sum -c -) < linux.sha256
endif

define fail
	@rc=0; $(2) > /dev/null || rc=$$?; echo "$(1) exit=$$rc expected=$(3)"; test "$$rc" = "$(3)"
endef

certify: programs
	@shasum -a256 "$(EV_BIN)"/evidentia_store "$(EV_BIN)"/evidentia_kernel_v2
	@cat "$(EV)"/specs/native/induction.evp "$(EV)"/specs/native/arithmetic.evp $(BASE)/proofs/Butterfly.evp proofs/Loops.evp >$(D)/terms
	@$(STORE) author $(D)/terms $(D)/Loops.omev2
	@cmp proofs/Loops.omev2 $(D)/Loops.omev2
	@$(KERNEL) $(D)/Loops.omev2 --no-axioms --require-root $(ROOT)
	@$(STORE) goals $(D)/Loops.omev2 >$(D)/goals.txt
	@cmp $(D)/goals.txt proofs/goals.txt;test "$$(grep -c '^goal Loops[.]' $(D)/goals.txt)" = 14
	@for t in Local Duplicate Unshared; do \
	  $(STORE) author proofs/$$t.evp $(D)/$$t.false $(D)/Loops.omev2; \
	  rc=0;$(KERNEL) $(D)/$$t.false --no-axioms || rc=$$?; echo "$$t exit=$$rc"; test "$$rc" = 76; done
	@$(KERNEL) $(BASE)/om34/proofs/Channels.omev2 --no-axioms --require-root 97d288b3ca36445a05038e514bfda02b699dc4a80edfa6a4deb2acef0648241e

profiles: programs
ifneq ($(shell uname -s),Darwin)
	@test "$$(sha256sum <"$(SEED)"|cut -d' ' -f1)" = 6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173
	@test "$$(sha256sum <"$(MV)/seed/ng/om4/cap_check.om"|cut -d' ' -f1)" = fbd271c19c60fd82a5bffc2202e3c90c3dbe5066c309af929a30da2c14169ee1
	@test "$$(sha256sum <"$(MV)/seed/ng/om4/cap_exec.om"|cut -d' ' -f1)" = 21033293151d83c31acfcc131e26c625bd421d698567e415fb6afdbc967ea183
	@for n in cap_check cap_exec; do $(LIMIT) "$(SEED)" <"$(MV)/seed/ng/om4/$$n.om" >$(D)/$$n;chmod 700 $(D)/$$n;sha256sum $(D)/$$n;done
	@for n in Loops Cases;do $(LIMIT) $(D)/cap_check --check $$n.om4cap; \
	  $(LIMIT) $(D)/cap_exec --emit-om4c $$n.om4cap $(D)/$$n.om4c; \
	  $(LIMIT) $(D)/cap_exec --verify-om4c $(D)/$$n.om4c;cmp $$n.om4c $(D)/$$n.om4c;done
	@sed 's/^claim_tier=1/claim_tier=2/' Cases.om4cap >$(D)/promote
	@sed 's/^self_cert=0/self_cert=1/' Loops.om4cap >$(D)/circular
	@sed 's/claimed_hi=48/claimed_hi=49/;s/^claimed_domain_hi=48/claimed_domain_hi=49/' Cases.om4cap >$(D)/extra
	$(call fail,promotion,$(D)/cap_check --check $(D)/promote,73)
	$(call fail,circular,$(D)/cap_check --check $(D)/circular,76)
	$(call fail,oversized,$(D)/cap_check --check $(D)/extra,74)
else
	@echo 'Mac checks exact OM-4 objects. Linux also rebuilds the profiles.'
endif

inputs: compile certify
	@cat $(BASE)/om34/Channels.om4cap $(BASE)/om34/Channels.om4c $(BASE)/om34/proofs/Channels.omev2 >$(D)/admission
	@$(D)/tcW4 A <$(D)/admission
	@$(D)/tcEmit E >$(D)/code
	@test "$$(shasum -a256 <$(D)/code|cut -d' ' -f1)" = 4ccc9d00c9b7773fcdd146fbce8de2536d15f2ea684d6d480677925ac6593068
	@$(LIMIT) $(D)/Samples C >$(D)/full.tsv;cmp $(D)/full.tsv evidence/full.tsv
	@$(LIMIT) $(D)/Signals D <$(D)/full.tsv >$(D)/direct.tsv;cmp $(D)/direct.tsv evidence/direct.tsv
	@$(LIMIT) $(D)/Signals I <$(D)/direct.tsv | cmp - $(D)/full.tsv

packet:
	@test -n "$(D)" && test -d "$(D)"
	@$(D)/$(ENC) A <$(D)/full.tsv >$(D)/$(DIGITS).tsv;cmp $(D)/$(DIGITS).tsv evidence/$(DIGITS).tsv
	@cat $(D)/$(DIGITS).tsv
	@$(D)/$(ENC) P <$(D)/full.tsv >$(F).tsv
	@cat $(D)/code $(F).tsv >$(F).input
	@$(D)/tcDry D <$(F).input >$(F).frame
	@$(D)/tcPacket <$(F).frame
	@$(LIMIT) $(D)/tcDry S <$(F).input >$(F).raw
	@$(D)/tcDry P <$(F).input >$(F).digits
	@$(D)/characters transform <$(F).digits >$(F).planes
	@cat $(F).input $(F).raw |$(D)/tcDry U |cmp - $(F).planes
	@cat $(F).input $(F).raw |$(D)/tcDry T >$(F).returned
	@$(D)/characters transform <$(F).tsv |cmp - $(F).returned
	@$(D)/characters invert <$(F).returned |cmp - $(F).tsv
	@cat $(D)/admission $(F).input $(F).raw |$(D)/tcW4 R >$(F).w4
	@cat $(F).w4;cmp $(F).w4 evidence/$(CHANNEL).tsv
	@$(D)/$(ENC) R <$(F).returned >$(F).whole;cmp $(F).whole $(D)/direct.tsv
	@shasum -a256 $(F).input $(F).frame $(F).raw $(F).returned $(F).w4

first: inputs
	@$(MAKE) --no-print-directory packet D="$(D)" NAME=initial ENC=Original DIGITS=original CHANNEL=first-channel

current: first
	@$(MAKE) --no-print-directory packet D="$(D)" NAME=loops ENC=Signals DIGITS=activity CHANNEL=channel
	@cmp $(D)/initial.whole $(D)/loops.whole

score: current
	@$(D)/Signals M <$(D)/loops.whole >$(D)/pairs.tsv
	@$(D)/Recover <$(D)/pairs.tsv >$(D)/forecast.tsv
	@shasum -a256 $(D)/pairs.tsv $(D)/forecast.tsv
	@$(D)/Samples K >$(D)/key.tsv
	@cat $(D)/forecast.tsv $(D)/loops.whole $(D)/key.tsv >$(D)/combined
	@$(D)/Grade C <$(D)/combined >$(D)/scores.tsv
	@$(D)/Grade S <$(D)/combined >$(D)/totals.tsv
	@for n in pairs forecast key scores totals;do cmp $(D)/$$n.tsv evidence/$$n.tsv;done
	@cat $(D)/totals.tsv;sed -n '12p;24p;36p;48p' $(D)/scores.tsv
	@for p in trace.pin radix.pin;do sed -n '3,$$p' "$$p"|sed 's|  build/|  $(D)/|'|shasum -a256 -c -;done

matrix: score
	@cat $(D)/full.tsv $(D)/loops.whole >$(D)/both
	@$(LIMIT) $(D)/Matrix C <$(D)/both >$(D)/hist.tsv
	@$(LIMIT) $(D)/Mass <$(D)/hist.tsv >$(D)/mass.tsv
	@cat $(D)/hist.tsv $(D)/mass.tsv|$(LIMIT) $(D)/Bounds >$(D)/decimal.tsv
	@for n in hist mass decimal; do cmp $(D)/$$n.tsv evidence/$$n.tsv;done
	@cat $(D)/decimal.tsv;sed -n '59p;119p;179p;239p' $(D)/mass.tsv

display: matrix
	@$(D)/Panel M <$(D)/loops.whole >$(D)/local.part
	@$(D)/Panel T <$(D)/mass.tsv >$(D)/time.part
	@cat opening.html $(D)/local.part turn.html $(D)/time.part ending.html >$(D)/reading.html
	@shasum -a256 $(D)/reading.html

PROOF := Loops.om4cap Loops.om4c $(D)/Loops.omev2 $(D)/goals.txt proofs/Loops.evp
OBS := Cases.om4cap Cases.om4c $(D)/scores.tsv PLAN.md RADIX.md TRACE.md
MEASURE := $(D)/full.tsv $(D)/loops.whole $(D)/pairs.tsv $(D)/forecast.tsv $(D)/key.tsv $(D)/totals.tsv
MORE := $(D)/hist.tsv $(D)/mass.tsv $(D)/decimal.tsv $(D)/activity.tsv
REPLIES := $(D)/loops.w4 $(D)/loops.input $(D)/loops.raw

bind: display profiles
	@cat $(PROOF) $(OBS) $(MEASURE) $(MORE) $(REPLIES) >$(D)/bound
	@wc -c $(D)/bound;shasum -a256 $(D)/bound
	@$(D)/Attach <$(D)/bound

reject: bind
	$(call fail,missing edge,$(D)/Samples X,81)
	$(call fail,wrong count stream,$(D)/Signals P <$(D)/direct.tsv,86)
	$(call fail,wrong base,$(D)/Original R <$(D)/loops.returned,89)
	$(call fail,missing answer byte,head -c 88 $(D)/loops.returned|$(D)/Signals R,65)
	$(call fail,all modes in restricted stream,$(D)/Recover <$(D)/direct.tsv,91)
	$(call fail,missing pairs,head -c 10111 $(D)/pairs.tsv|$(D)/Recover,65)
	@sed '1s/274877906944/274877906943/' $(D)/pairs.tsv >$(D)/bad-pair
	$(call fail,invalid adjacency,$(D)/Recover <$(D)/bad-pair,92)
	@sed '1s/68719476736/68719476735/' $(D)/forecast.tsv >$(D)/wrong
	$(call fail,damaged prediction,cat $(D)/wrong $(D)/loops.whole $(D)/key.tsv | $(D)/Grade S,85)
	$(call fail,missing key,cat $(D)/forecast.tsv $(D)/loops.whole|$(D)/Grade S,65)
	@sed '1s/2199057465410/2199057465411/' $(D)/key.tsv >$(D)/bad-key
	$(call fail,wrong edge map,cat $(D)/forecast.tsv $(D)/loops.whole $(D)/bad-key | $(D)/Grade S,93)
	@sed 's/^36[[:space:]]2207646876162[[:space:]]7[[:space:]]11$$/36 2207646876162 8 11/' $(D)/key.tsv >$(D)/bad-local
	$(call fail,wrong triple,cat $(D)/forecast.tsv $(D)/loops.whole $(D)/bad-local | $(D)/Grade S,94)
	$(call fail,perturbed matrix,$(D)/Matrix X <$(D)/both,89)
	@sed '1s/17592186044416/1/' $(D)/direct.tsv>$(D)/out
	$(call fail,exponent outside domain,cat $(D)/full.tsv $(D)/out|$(D)/Matrix C,87)
	@sed '1s/^1.1/1 0/' $(D)/hist.tsv >$(D)/no-ground
	$(call fail,missing ground state,$(D)/Mass <$(D)/no-ground,82)
	@sed '1s/[.]6/.7/' $(D)/mass.tsv >$(D)/bad-ratio
	@sed '1s/1$$/0/' $(D)/mass.tsv >$(D)/bad-flag
	$(call fail,wrong decimal,cat $(D)/hist.tsv $(D)/bad-ratio|$(D)/Bounds,88)
	$(call fail,wrong exactness,cat $(D)/hist.tsv $(D)/bad-flag|$(D)/Bounds,88)
	$(call fail,truncated panel,head -c 1127 $(D)/mass.tsv|$(D)/Panel T,65)
	@cp $(D)/loops.raw $(D)/bad-word;printf '\377'|dd of=$(D)/bad-word bs=1 count=1 seek=3 conv=notrunc 2>/dev/null
	$(call fail,changed result word,cat $(D)/loops.input $(D)/bad-word|$(D)/tcDry T,94)
	$(call fail,changed proof profile,cat Loops.om4cap Cases.om4c $(D)/Loops.omev2 $(D)/goals.txt proofs/Loops.evp $(OBS) $(MEASURE) $(MORE) $(REPLIES)|$(D)/Attach,61)
	$(call fail,wrong reply,cat $(PROOF) $(OBS) $(MEASURE) $(MORE) $(D)/loops.w4 $(D)/loops.input $(D)/initial.raw|$(D)/Attach,61)
	$(call fail,missing reply,cat $(PROOF) $(OBS) $(MEASURE) $(MORE) $(D)/loops.w4 $(D)/loops.input|$(D)/Attach,60)
	$(call fail,trailing data,cat $(D)/bound $(D)/totals.tsv|$(D)/Attach,60)

final: reject
	@(cd $(D) && shasum -a256 -c -) < outputs.sha256
	@echo 'CPU_REPLAY_PASS host transfer, two encodings, 48 cases, traces, proofs, adverse tests.'
	@echo 'GPU verdict=NOT_RUN. The host uses the packet format only.'
