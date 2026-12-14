UNITS := forecast sweep checkBand observe mixture assess certify lowMore upperMore pairMore judge View edgeRead edgeFirst edgeFit Border nextLow nextHigh Endpoint Bound Wide EndAudit Totals Anchor
# Host operations only. The search, decoder, arithmetic and proof tools use Omega.
.DEFAULT_GOAL := check
.NOTPARALLEL:
SHELL := /bin/bash
.PHONY: check replay inspect proof references run audit prepare assemble compile
.PHONY: postscore later endings verifyCounts
.PHONY: freeze saved measure decode assess extend score verify capsule profile negative compare
D ?=
MV ?= $(HOME)/workspace/omega-mv
EV ?= $(HOME)/workspace/omega-evidentia
OMC ?= ./omc
MAC_OMC ?= $(HOME)/.local/bin/omc
INSPECTOR ?= $(HOME)/.local/bin/omega-inspector
LIMIT ?= timeout -k 3 240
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
ROOT := 4b11071454a0f27f95c6f7c94ffe28b60ff761d6a7db5d657c2c2480ef93b35f
WAVES := ../../../evidence/waves
BASE := ../../evidence
PREV := ../evidence
J := $(abspath $(D))/steps/build/units
N := $(abspath $(D))/base/build/units
R := $(D)/rows
FIT := list-P list-R mixed-P mixed-R predictions predictions-R recovery recovery-R case wrong order
TEST := transfer-P transfer-R transfer-order keys outcomes outcomes-R changed
EDGE := halo-P halo-R edge-P edge-R edge-order edge-outcomes edge-outcomes-R border-P border-R exceptions-P exceptions-R
LAST := last-E last-F last-P last-R endpoints-P endpoints-R endpoints-order last-keys trials-P trials-R totals-P totals-R weights
SOURCE := saved
MODE_check := run
MODE_replay := run
MODE_inspect := audit
MODE_proof := verify
MODE_references := compare

check replay proof inspect references:
	@set -e; mkdir -p build; d=$$(mktemp -d build/run.XXXXXXXX); echo "Directory $$d"; \
	  $(MAKE) --no-print-directory $(MODE_$@) D="$$d" SOURCE=$(if $(filter replay,$@),measure,saved)

run: capsule profile negative
	@echo 'PASS both orders, both tests, OM-4 objects and adverse cases. Readings from $(SOURCE).'

prepare:
	@test -n "$(D)" && test -d "$(D)" && test "$(D)" != build
	@mkdir -p "$(J)" "$(N)" "$(R)" "$(D)/blocks" "$(D)/more"
	@ln -s "$(abspath ..)/assembled.sha256" "$(J)/../../assembled.sha256"
	@ln -s "$(abspath ../..)/assembled.sha256" "$(N)/../../assembled.sha256"
	@$(MAKE) -s --no-print-directory -C .. assemble D="$(J)" P="$(N)" MV="$(abspath $(MV))"
	@sed -n '2p' plan.pin | shasum -a 256 -c -
	@tail -n +3 plan.pin | (cd .. && shasum -a 256 -c -)

assemble: prepare
	@set -eo pipefail; { sed -n '1,556p;593,596p' "$(J)/record.om";cat forecast.om; } >$(D)/forecast.om
	@set -eo pipefail; sed 's/29856/65536/g;s/29695/53247/g;s/29855/65535/g;s/49152/98304/g;s/for j ulong 14304$$/for j ulong sub ulong 65536 15552 bound 65536/;s/for j ulong 128$$/for j ulong 1024/;s/128\.0f64 0\.5f64$$/1024.0f64 0.5f64/;s/block = natural 28 true/block = natural 51 true/;s/if lt block 14$$/if lt block 28/' "$(N)/wide.om" >$(D)/sweep.om
	@set -eo pipefail; { sed -n '1,154{s/2097152/4194304/g;s/global height ulong 32768/global height ulong 40960/;p;};183,237p;252,268p' "$(N)/reference.om";cat checkBand.om; } >$(D)/checkBand.om
	@set -eo pipefail; { sed -n '1,55{s/global height ulong 32768/global height ulong 40960/;p;};77,431p;505,529p;582,611p' "$(J)/expand.om"; cat observe.om; } >$(D)/observe.om
	@set -eo pipefail; { sed -n '1,497{s/2097152/4194304/g;p;}' "$(J)/steps.om";sed -n '/^fn newKernel /,/^end$$/p' forecast.om;cat mixture.om; } >$(D)/mixture.om
	@set -eo pipefail; { sed -n '1,8p;13,16{s/2097152/8388608/g;p;}' "$(N)/reference.om";sed -n '1,/^fn tableSlot /{ /^fn tableSlot /!p; }' assess.om;sed -n '17,154{s/2097152/8388608/g;p;}' "$(N)/reference.om";sed -n '348,354p;418,424p;431,434p' "$(J)/record.om";sed -n '/^fn tableSlot /,$$p' assess.om; } >$(D)/assess.om
	@set -eo pipefail; { sed -n '1,9p;26,35p;47p' "$(J)/emit.om" | sed 's/theorem Replay[.]/theorem Measured./';sed -n '/^text predHead /p;/^text recHead /p;/^text siteHead /p' assess.om | sed 's/"$$/\\n"/';sed -n '1,/^fn signedIn /{ /^fn signedIn /!p; }' certify.om;sed -n '49,283p' "$(J)/emit.om";sed -n '/^fn signedIn /,$$p' certify.om; } >$(D)/certify.om
	@set -eo pipefail; sed 's/20672/32768/g;s/20671/32767/g;s/put dimensions 2 20608/put dimensions 2 30976/;s/put dimensions 3 20$$/put dimensions 3 30/;s/if lt chunk 15$$/if lt chunk 20/;s/not le scale 3\.0f64/not le scale 4.0f64/' "$(J)/expand.om" >$(D)/lowMore.om
	@set -eo pipefail; sed 's/20672/32768/g;s/20671/32767/g;s/which = natural 5 true/which = natural 10 true/;s/first = add ulong 15233/first = add ulong 20481/;s/if gt n 20480$$/if gt n 30848/' $(D)/observe.om >$(D)/upperMore.om
	@set -eo pipefail; sed 's/20672/32768/g;s/5400000/8388608/;s/20609/30977/g;s/20607/30975/g;s/20608/30976/g;s/20480/30848/g;s/for i ulong 5248$$/for i ulong sub ulong 30849 15233 bound 16384/;s/150000/220000/g;s/not le scale 3\.0f64/not le scale 4.0f64/' $(D)/mixture.om >$(D)/pairMore.om
	@set -eo pipefail; { sed -n '1,18{s/cells long 145000/cells long 300000/;p;};20p;22,24p' $(D)/assess.om;sed -n '9,13p;18,19{s/20609/30977/g;p;};31p' "$(J)/record.om";sed -n '25,204{s/15361/20609/g;s/20352/30848/g;s/natural 20608/natural 30976/;p;};273,276p;308,323p;349,357p;385,446p' $(D)/assess.om;sed -n '85,110p;314,324p;341,347p;363,417{s/20607/30975/g;s/10304/15488/g;s/for i ulong 150$$/for i ulong 180/;p;}' "$(J)/record.om"; sed -n '1,/^fn contrast /{ /^fn contrast /!p; }' judge.om;sed -n '447,463{s/for g ulong 6/for g ulong 3/;s/4992/10240/g;s/15361/20609/g;p;};478,511{s/4992/10240/g;s/15361/20609/g;s/70000/150000/g;p;}' $(D)/assess.om; sed -n '/^fn contrast /,$$p' judge.om; } >$(D)/judge.om
	@set -eo pipefail; { sed -n '1,24p' $(D)/assess.om;sed -n '1,/^fn shortNumber /{ /^fn shortNumber /!p; }' View.om;sed -n '25,348p;433,446p' $(D)/assess.om;sed -n '662,695p' "$(J)/picture.om";sed -n '/^fn shortNumber /,$$p' View.om; } >$(D)/View.om
	@set -eo pipefail; sed 's/if gt n 30848$$/if gt n 30976/' $(D)/upperMore.om >$(D)/edgeRead.om
	@set -eo pipefail; sed 's/natural 30848 false/natural 30976 false/;s/sub ulong 30849 15233/sub ulong 30977 15233/' $(D)/pairMore.om >$(D)/edgeFirst.om
	@set -eo pipefail; { sed -n '1,546{s/natural 30848 false/natural 30976 false/;p;}' $(D)/pairMore.om; cat edgeFit.om; sed -n '556,$${s/sub ulong 30849 15233/sub ulong 30977 15233/;p;}' $(D)/pairMore.om; } >$(D)/edgeFit.om
	@set -eo pipefail; { sed -n '1,30p' $(D)/judge.om; sed -n '1,/^fn compareFits /{ /^fn compareFits /!p; }' Border.om;sed -n '31,383p;455,464p;548,566p' $(D)/judge.om; sed -n '/^fn compareFits /,$$p' Border.om; } >$(D)/Border.om
	@set -eo pipefail; sed 's/put dimensions 2 30976/put dimensions 2 32640/;s/put dimensions 3 30$$/put dimensions 3 31/;s/if lt chunk 20$$/if lt chunk 30/' $(D)/lowMore.om >$(D)/nextLow.om
	@set -eo pipefail; sed 's/which = natural 10 true/which = natural 11 true/;s/if gt n 30976$$/if gt n 32640/' $(D)/edgeRead.om >$(D)/nextHigh.om
	@set -eo pipefail; { sed -n '1,583{s/taps f64 8388608/taps f64 9000000/;s/30977/32641/g;s/30976/32640/g;s/30975/32639/g;s/220000/240000/;p;}' $(D)/edgeFit.om;cat Endpoint.om; } >$(D)/Endpoint.om
	@set -eo pipefail; { sed -n '1,447{s/^    exit 87$$/    exit 81/;s/^fn halfMove x f64 y f64 hx f64 method ulong to f64$$/fn halfMove x f64 y f64 hx f64 method ulong n ulong step ulong to f64/;p;}' $(D)/Endpoint.om;cat Bound.om;sed -n '451,$$p' $(D)/Endpoint.om|sed 's/proposal = halfMove xold orig hx method$$/proposal = halfMove xold orig hx method n step/;s/^  solve 4 backwards$$/  digits 4\n  finish\n  solve 4 backwards/'; } >$(D)/Bound.om
	@set -eo pipefail; sed '267s/10000\.0f64/1000000.0f64/;448s/10000\.0f64/1000000.0f64/' $(D)/Endpoint.om >$(D)/Wide.om
	@set -eo pipefail; { sed -n '1,30{s/30977/32513/g;p;}' $(D)/judge.om; sed -n '1,/^fn checkSize /{ /^fn checkSize /!p; }' EndAudit.om;sed -n '31,399{s/20609/30977/g;s/30848/32512/g;s/30976/32512/g;s/30975/32511/g;s/bound 15488/bound 16256/g;s/for i ulong 180$$/for i ulong 192/;p;};510,528p' $(D)/judge.om;sed -n '/^fn checkSize /,$$p' EndAudit.om; } >$(D)/EndAudit.om
	@set -eo pipefail; { sed -n '1,22{s/theorem Measured[.]/theorem Report./;p;}' $(D)/certify.om; sed -n '/^text cornerHeader /p' Border.om | sed 's/"$$/\\n"/';sed -n '/^text totalHeader /p' EndAudit.om | sed 's/"$$/\\n"/';sed -n '1,/^fn readScores /{ /^fn readScores /!p; }' Totals.om; sed -n '47,281p' $(D)/certify.om; sed -n '/^fn readScores /,$$p' Totals.om; } >$(D)/Totals.om
	@set -eo pipefail; { sed -n '1,14p' "$(J)/seal.om";sed -n '1,/^fn main /{ /^fn main /!p; }' Anchor.om;sed -n '30,271{s/while gt left 0 bound 12$$/while gt left 0 bound 160/;p;}' "$(J)/seal.om";sed -n '/^fn main /,$$p' Anchor.om; } >$(D)/Anchor.om
	@cd "$(D)" && shasum -a 256 -c ../../assembled.sha256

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

define reject
@set -e; rc=0; $(2) > $(D)/out 2>&1 || rc=$$?; echo "$(1) exit=$$rc"; test "$$rc" = "$(3)"
endef


# Check the frozen arithmetic and fitted lists before any new measurements.
freeze: compile
	@cat $(BASE)/window.tsv $(BASE)/E.tsv $(PREV)/E-new.tsv > $(D)/raw
	@cat $(WAVES)/labels.tsv $(BASE)/labels-more.tsv $(PREV)/keys.tsv > $(D)/key
	@cat $(D)/raw $(PREV)/P.tsv $(D)/key > $(D)/known
	@set -eo pipefail; for s in P R; do \
	  $(LIMIT) $(D)/forecast $$s < $(D)/known > $(R)/list-$$s.tsv; \
	  cmp $(R)/list-$$s.tsv evidence/list-$$s.tsv; done; \
	  for t in logs/{Linux,Apple}-frozen.pin; do tail -n +2 $$t | \
	  sed 's|  build/|  $(D)/|;s|  evidence/|  $(R)/|' | shasum -a 256 -c -; done
	@cat $(WAVES)/search.tsv $(BASE)/heights.tsv > $(D)/all
	@head -n 32768 $(D)/all > $(D)/low-list
	@echo 'c95f98c36e707d8de28a7644c425bb1c5129b91a1de234654e0c0907aafd9181  $(D)/low-list' | shasum -a 256 -c -

saved: freeze
	@set -e; for t in heights high-P high-R; do cp evidence/$$t.tsv $(R)/; done

# Long replay starts with the higher-frequency search. No reference data used.
measure: freeze
	@set -eo pipefail; for b in {28..51}; do echo "Search block $$b"; \
	  echo "$$b" | $(LIMIT) $(D)/sweep Z > $(D)/blocks/z$$b; done
	@cat $(D)/blocks/z?? > $(R)/heights.tsv
	@cmp $(R)/heights.tsv evidence/heights.tsv
	@set -eo pipefail; for s in P R; do for b in {0..5}; do echo "High $$s$$b"; \
	  { echo "$$b"; cat $(R)/heights.tsv; } | $(LIMIT) $(D)/observe $$s > $(D)/blocks/$$s$$b; done; \
	  cat $(D)/blocks/$$s? > $(R)/high-$$s.tsv; cmp $(R)/high-$$s.tsv evidence/high-$$s.tsv; done
	@set -eo pipefail; for s in E F; do for b in {20..30}; do echo "Lower extension $$s$$b"; \
	  { echo "$$b"; cat $(D)/low-list; } | $(LIMIT) $(D)/lowMore $$s > $(D)/more/$$s$$b; done; \
	  cat $(D)/more/$$s?? > $(D)/more/$$s; tail -n 128 $(PREV)/$$s-new.tsv > $(D)/edge; \
	  head -n 128 $(D)/more/$$s | cmp - $(D)/edge; tail -n +129 $(D)/more/$$s > $(R)/low-$$s.tsv; \
	  cmp $(R)/low-$$s.tsv evidence/low-$$s.tsv; done
	@set -eo pipefail; for s in P R; do for b in {0..10}; do echo "Upper extension $$s$$b"; \
	  { echo "$$b"; cat $(R)/heights.tsv; } | $(LIMIT) $(D)/upperMore $$s > $(D)/more/$$s$$b; done; \
	  cat $(D)/more/$$s? $(D)/more/$${s}10 > $(R)/upper-$$s.tsv; cmp $(R)/upper-$$s.tsv evidence/upper-$$s.tsv; done

decode: $(SOURCE)
	@set -eo pipefail; for s in P R; do \
	  if test $$s = P; then cut -f1,4,5 $(R)/high-$$s.tsv > $(D)/y-$$s; else cp $(R)/high-$$s.tsv $(D)/y-$$s; fi; \
	  cat $(D)/raw $(D)/y-$$s | $(LIMIT) $(D)/mixture $$s > $(R)/mixed-$$s.tsv; \
	  cut -f1,6 $(PREV)/$$s.tsv > $(D)/old-$$s; cut -f1,2 $(R)/mixed-$$s.tsv | cmp - $(D)/old-$$s; \
	  cat $(R)/list-$$s.tsv $(R)/high-$$s.tsv $(R)/mixed-$$s.tsv > $(D)/tables-$$s; done

assess: decode
	@$(LIMIT) $(D)/assess P < $(D)/tables-P > $(R)/predictions.tsv
	@$(LIMIT) $(D)/assess R < $(D)/tables-R > $(R)/predictions-R.tsv
	@$(LIMIT) $(D)/assess M < $(D)/tables-P > $(R)/recovery.tsv
	@$(LIMIT) $(D)/assess N < $(D)/tables-R > $(R)/recovery-R.tsv
	@$(LIMIT) $(D)/assess S < $(D)/tables-P > $(R)/case.tsv
	@$(LIMIT) $(D)/assess E < $(D)/tables-P > $(R)/wrong.tsv
	@cat $(D)/tables-P $(D)/tables-R | $(LIMIT) $(D)/assess C > $(R)/order.tsv
	@set -e; for t in $(FIT); do cmp $(R)/$$t.tsv evidence/$$t.tsv; done
	@set -eo pipefail; sed -n '2,5p' transfer.pin | sed 's|  build/|  $(D)/|' | shasum -a 256 -c -
	@tail -n +6 transfer.pin | (cd $(R) && shasum -a 256 -c -)
	@cat $(R)/case.tsv $(R)/predictions.tsv $(R)/recovery.tsv > $(D)/facts

extend: assess
ifeq ($(SOURCE),saved)
	@set -e; for t in low-E low-F upper-P upper-R; do cp evidence/$$t.tsv $(R)/; done
endif
	@cat $(D)/raw $(R)/low-E.tsv > $(D)/extended
	@set -eo pipefail; for s in P R; do \
	  cat $(R)/high-$$s.tsv $(R)/upper-$$s.tsv > $(D)/full-$$s; \
	  if test $$s = P; then cut -f1,4,5 $(D)/full-$$s > $(D)/h-$$s; else cp $(D)/full-$$s $(D)/h-$$s; fi; \
	  cat $(D)/extended $(D)/h-$$s | $(LIMIT) $(D)/pairMore $$s > $(R)/transfer-$$s.tsv; done
	@set -eo pipefail; for t in logs/{Linux,Apple}-transfer.pin; do tail -n +2 $$t | \
	  sed 's|  build/|  $(D)/|;s|  evidence/|  $(R)/|' | shasum -a 256 -c -; done
	@cat $(R)/low-E.tsv $(R)/upper-P.tsv $(R)/transfer-P.tsv $(R)/low-F.tsv $(R)/upper-R.tsv $(R)/transfer-R.tsv > $(D)/pairs
	@$(LIMIT) $(D)/judge H < $(D)/pairs > $(R)/transfer-order.tsv
	@cmp $(R)/transfer-order.tsv evidence/transfer-order.tsv

# Only this target needs the new arithmetic answers. Validate both older prefixes.
score: extend
	@$(LIMIT) $(D)/judge K > $(D)/original-sieve
	@$(LIMIT) $(D)/judge J > $(D)/original-trial
	@cmp $(D)/key $(D)/original-sieve
	@cmp $(D)/key $(D)/original-trial
	@$(LIMIT) $(D)/judge S > $(D)/sieve
	@$(LIMIT) $(D)/judge T > $(D)/trial
	@cmp $(D)/trial $(D)/sieve
	@head -n 20479 $(D)/trial | cmp - $(D)/key
	@tail -n 10240 $(D)/trial > $(R)/keys.tsv
	@cat $(D)/pairs $(R)/keys.tsv > $(D)/grade
	@$(LIMIT) $(D)/judge G < $(D)/grade > $(R)/outcomes.tsv
	@$(LIMIT) $(D)/judge R < $(D)/grade > $(R)/outcomes-R.tsv
	@$(LIMIT) $(D)/judge E < $(D)/grade > $(R)/changed.tsv
	@set -e; for t in $(TEST); do cmp $(R)/$$t.tsv evidence/$$t.tsv; done
	@cat $(R)/recovery.tsv $(R)/outcomes.tsv

# This comparison was chosen after the original transfer. Freeze the original first.
postscore: score
	@set -eo pipefail; tail -n +2 edge.pin | sed 's|  evidence/|  $(R)/|' | shasum -a 256 -c -
	@set -eo pipefail; for m in P R; do \
	  { echo 10; cat $(R)/heights.tsv; } | $(LIMIT) $(D)/edgeRead $$m > $(D)/tail-$$m; \
	  tail -n 128 $(R)/upper-$$m.tsv > $(D)/edge-first; head -n 128 $(D)/tail-$$m | cmp - $(D)/edge-first; \
	  tail -n +129 $(D)/tail-$$m > $(R)/halo-$$m.tsv; cmp $(R)/halo-$$m.tsv evidence/halo-$$m.tsv; \
	  if test $$m = P; then cut -f1,4,5 $(R)/halo-$$m.tsv > $(D)/rest-$$m; else cp $(R)/halo-$$m.tsv $(D)/rest-$$m; fi; \
	  cat $(D)/extended $(D)/h-$$m $(D)/rest-$$m > $(D)/edgein-$$m; \
	  $(LIMIT) $(D)/edgeFit $$m < $(D)/edgein-$$m > $(R)/edge-$$m.tsv; \
	  cut -f1,2 $(R)/transfer-$$m.tsv > $(D)/low-base; cut -f1,2 $(R)/edge-$$m.tsv | cmp - $(D)/low-base; \
	  cat $(R)/transfer-$$m.tsv $(R)/edge-$$m.tsv $(R)/keys.tsv > $(D)/border-$$m; \
	  $(LIMIT) $(D)/Border M < $(D)/border-$$m > $(R)/border-$$m.tsv; \
	  $(LIMIT) $(D)/Border E < $(D)/border-$$m > $(R)/exceptions-$$m.tsv; done
	@cat $(R)/low-E.tsv $(R)/upper-P.tsv $(R)/edge-P.tsv $(R)/low-F.tsv $(R)/upper-R.tsv $(R)/edge-R.tsv > $(D)/edge-pairs
	@$(LIMIT) $(D)/judge H < $(D)/edge-pairs > $(R)/edge-order.tsv
	@cat $(D)/edge-pairs $(R)/keys.tsv > $(D)/edge-grade
	@$(LIMIT) $(D)/judge G < $(D)/edge-grade > $(R)/edge-outcomes.tsv
	@$(LIMIT) $(D)/judge R < $(D)/edge-grade > $(R)/edge-outcomes-R.tsv
	@set -e; for t in $(EDGE); do cmp $(R)/$$t.tsv evidence/$$t.tsv; done
	@cat $(R)/border-P.tsv
	@set -eo pipefail; tail -n +2 endpoints.pin | sed 's|  evidence/|  $(R)/|' | shasum -a 256 -c -
	@sed -n '2,5p' range.pin | sed 's|  build/|  $(D)/|' | shasum -a 256 -c -
	@mkdir -p $(D)/last

# The last 256 old readings in each order must match, including the old context.
later: postscore
ifeq ($(SOURCE),measure)
	@set -eo pipefail; for s in E F; do for b in 30 31; do echo "Last lower $$s$$b"; \
	  { echo "$$b"; cat $(D)/low-list; } | $(LIMIT) $(D)/nextLow $$s > $(D)/last/$$s$$b; done; \
	  cat $(D)/last/$$s?? > $(D)/last/$$s; tail -n 256 $(R)/low-$$s.tsv > $(D)/last/overlap; \
	  head -n 256 $(D)/last/$$s | cmp - $(D)/last/overlap; tail -n +257 $(D)/last/$$s > $(R)/last-$$s.tsv; done
	@set -eo pipefail; for s in P R; do for b in 10 11; do echo "Last higher $$s$$b"; \
	  { echo "$$b"; cat $(R)/heights.tsv; } | $(LIMIT) $(D)/nextHigh $$s > $(D)/last/$$s$$b; done; \
	  cat $(D)/last/$$s?? > $(D)/last/$$s; { tail -n 128 $(R)/upper-$$s.tsv; cat $(R)/halo-$$s.tsv; } > $(D)/last/overlap; \
	  head -n 256 $(D)/last/$$s | cmp - $(D)/last/overlap; tail -n +257 $(D)/last/$$s > $(R)/last-$$s.tsv; done
else
	@set -e; for s in E F P R; do cp evidence/last-$$s.tsv $(R)/; done
endif
	@$(LIMIT) $(D)/Endpoint T > $(D)/schedule
	@cmp $(D)/schedule evidence/schedule.tsv
	@$(LIMIT) $(D)/Wide T | cmp - $(D)/schedule
	@set -eo pipefail; for s in P R; do \
	  cat $(R)/high-$$s.tsv $(R)/upper-$$s.tsv $(R)/halo-$$s.tsv $(R)/last-$$s.tsv > $(D)/last/all-$$s; \
	  if test $$s = P; then cut -f1,4,5 $(D)/last/all-$$s > $(D)/last/read-$$s; else cp $(D)/last/all-$$s $(D)/last/read-$$s; fi; \
	  cat $(D)/extended $(R)/last-E.tsv $(D)/last/read-$$s > $(D)/last/input-$$s; \
	  sed -n '/^30721[[:space:]]/,/^30848[[:space:]]/p' $(R)/transfer-$$s.tsv | cut -f1,3 > $(D)/last/first; \
	  sed -n '/^30721[[:space:]]/,/^30848[[:space:]]/p' $(R)/edge-$$s.tsv | cut -f3 > $(D)/last/second; \
	  paste $(D)/last/first $(D)/last/second > $(D)/last/fit-$${s}0; done

# Recreate the first comparison, including the pre-amendment numerical failure.
endings: later
	@set -eo pipefail; for s in P R; do \
	  { echo 0; cat $(D)/last/input-$$s; } | $(LIMIT) $(D)/Endpoint $$s > $(D)/last/known-$$s; \
	  cmp $(D)/last/known-$$s $(D)/last/fit-$${s}0; \
	  { echo 12; cat $(D)/last/input-$$s; } > $(D)/last/final-$$s; \
	  rc=0; $(LIMIT) $(D)/Bound $$s < $(D)/last/final-$$s > $(D)/last/failed-$$s || rc=$$?; \
	  echo "Unamended final block $$s returned $$rc"; test "$$rc" = 87; \
	  grep -A2 "^last $$s rc=87" logs/Apple-Bound.txt | tail -n 2 | cmp - $(D)/last/failed-$$s; \
	  { echo 12; cat $(D)/last/input-$$s; } | $(LIMIT) $(D)/Wide $$s > $(D)/last/repeat-$${s}12; \
	  tail -n 128 evidence/endpoints-$$s.tsv | cmp - $(D)/last/repeat-$${s}12; done
ifeq ($(SOURCE),measure)
	@set -eo pipefail; for s in P R; do \
	  { echo 0; cat $(D)/last/input-$$s; } | $(LIMIT) $(D)/Wide $$s | cmp - $(D)/last/fit-$${s}0; \
	  for b in {1..11}; do echo "Endpoint $$s$$b"; \
	    { echo "$$b"; cat $(D)/last/input-$$s; } | $(LIMIT) $(D)/Endpoint $$s > $(D)/last/fit-$$s$$b; \
	    { echo "$$b"; cat $(D)/last/input-$$s; } | $(LIMIT) $(D)/Wide $$s > $(D)/last/repeat-$$s$$b; \
	    cmp $(D)/last/fit-$$s$$b $(D)/last/repeat-$$s$$b; done; \
	  cat $(D)/last/repeat-$${s}[1-9] $(D)/last/repeat-$${s}1? > $(R)/endpoints-$$s.tsv; \
	  cmp $(R)/endpoints-$$s.tsv evidence/endpoints-$$s.tsv; done
else
	@cp evidence/endpoints-P.tsv evidence/endpoints-R.tsv $(R)/
	@set -eo pipefail; while read -r b left right stop; do \
	  if test "$$b" != 0; then sed -n "/^$$left[[:space:]]/,/^$$right[[:space:]]/p" $(R)/endpoints-P.tsv > $(D)/last/fit-P$$b; fi; done < $(D)/schedule
endif
	@tail -n +2 range.pin | sed 's|  build/|  $(D)/|' | shasum -a 256 -c -
	@set -eo pipefail; for pin in logs/{Apple,Linux}-endpoints.pin; do tail -n +2 $$pin | \
	  sed 's|  build/|  $(D)/|;s|  evidence/|  $(R)/|' | shasum -a 256 -c -; done
	@cat $(R)/endpoints-P.tsv $(R)/endpoints-R.tsv > $(D)/last/paired
	@$(LIMIT) $(D)/EndAudit H < $(D)/last/paired > $(R)/endpoints-order.tsv
	@$(LIMIT) $(D)/EndAudit K | cmp - $(D)/trial
	@$(LIMIT) $(D)/EndAudit J | cmp - $(D)/trial
	@$(LIMIT) $(D)/EndAudit S > $(D)/last/sieve
	@$(LIMIT) $(D)/EndAudit T > $(D)/last/trial
	@cmp $(D)/last/sieve $(D)/last/trial
	@head -n 30847 $(D)/last/trial | cmp - $(D)/trial
	@tail -n 1664 $(D)/last/trial > $(R)/last-keys.tsv
	@cat $(D)/last/paired $(R)/last-keys.tsv > $(D)/last/keyed
	@$(LIMIT) $(D)/EndAudit G < $(D)/last/keyed > $(R)/trials-P.tsv
	@$(LIMIT) $(D)/EndAudit R < $(D)/last/keyed > $(R)/trials-R.tsv
	@$(LIMIT) $(D)/EndAudit M < $(D)/last/keyed > $(R)/totals-P.tsv
	@$(LIMIT) $(D)/EndAudit N < $(D)/last/keyed > $(R)/totals-R.tsv
	@$(LIMIT) $(D)/EndAudit E < $(D)/last/keyed > $(R)/weights.tsv
	@set -e; for t in $(LAST); do cmp $(R)/$$t.tsv evidence/$$t.tsv; done
	@cat $(R)/totals-P.tsv

verifyCounts: verify endings
	@cat $(R)/outcomes.tsv $(R)/border-P.tsv $(R)/totals-P.tsv > $(D)/numbered
	@$(LIMIT) $(D)/Totals R < $(D)/numbered > $(D)/Recorded.evp
	@$(LIMIT) $(D)/Totals X > $(D)/BadColumn.evp
	@cmp $(D)/Recorded.evp proofs/Recorded.evp
	@cmp $(D)/BadColumn.evp proofs/BadColumn.evp
	@cat "$(EV)/specs/native/induction.evp" "$(EV)/specs/native/arithmetic.evp" ../proofs/Carry.evp $(D)/Recorded.evp > $(D)/proof-counts
	@$(STORE) author $(D)/proof-counts $(D)/Counts.omev2
	@$(KERNEL) $(D)/Counts.omev2 --no-axioms --require-root 44d838079b15bca185fe601dda41345702ad7ca0d57a56225ad6a1ef37a89495
	@cmp $(D)/Counts.omev2 proofs/Counts.omev2
	@$(STORE) goals $(D)/Counts.omev2 > $(D)/counts.txt
	@cmp $(D)/counts.txt proofs/counts.txt
	@test "$$(grep -c '^goal ' $(D)/counts.txt)" = 50
	@head -n 30 $(D)/goals > $(D)/common
	@head -n 30 $(D)/counts.txt | cmp - $(D)/common
	@$(STORE) author proofs/BadColumn.evp $(D)/badcolumn $(D)/Counts.omev2
	$(call reject,wrong arithmetic proof,$(KERNEL) $(D)/badcolumn --no-axioms,76)

verify: assess
	@shasum -a 256 < "$(EV_BIN)/evidentia_store"
	@shasum -a 256 < "$(EV_BIN)/evidentia_kernel_v2"
	@test "$$(shasum -a 256 < "$(EV)/specs/native/induction.evp" | cut -d' ' -f1)" = ab7d685d5b12ed88f57867b5562a8da31d7a8074da117dd634a582273a5a7009
	@test "$$(shasum -a 256 < "$(EV)/specs/native/arithmetic.evp" | cut -d' ' -f1)" = 65aef100cb242fa8ae9fec2dafc44ec418926ca8982005af8cb47aa9649aa8c3
	@$(LIMIT) $(D)/certify R < $(D)/facts > $(D)/Measures.evp
	@$(LIMIT) $(D)/certify X > $(D)/BadDigit.evp
	@cmp $(D)/Measures.evp proofs/Measures.evp
	@cmp $(D)/BadDigit.evp proofs/BadDigit.evp
	@cat "$(EV)/specs/native/induction.evp" "$(EV)/specs/native/arithmetic.evp" ../proofs/Carry.evp proofs/Probe.evp $(D)/Measures.evp > $(D)/terms
	@$(STORE) author $(D)/terms $(D)/Bands.omev2
	@$(KERNEL) $(D)/Bands.omev2 --no-axioms --require-root $(ROOT)
	@cmp $(D)/Bands.omev2 proofs/Bands.omev2
	@$(STORE) goals $(D)/Bands.omev2 > $(D)/goals
	@cmp $(D)/goals proofs/goals.txt
	@test "$$(grep -c '^goal ' $(D)/goals)" = 54
	@set -e; for t in BadWeight BadDigit BadTotal; do \
	  $(STORE) author proofs/$$t.evp $(D)/$$t.obj $(D)/Bands.omev2; \
	  rc=0; $(KERNEL) $(D)/$$t.obj --no-axioms || rc=$$?; \
	  echo "$$t exit=$$rc"; test "$$rc" = 76; done

PROOF := Bands.om4cap Bands.om4c $(D)/Bands.omev2 $(D)/goals
KNOWN := Known.om4cap Known.om4c $(R)/recovery.tsv
FRESH := Transfer.om4cap Transfer.om4c $(R)/outcomes.tsv
PAIRED := Counts.om4cap Counts.om4c $(D)/Counts.omev2 $(D)/counts.txt Boundary.om4cap Boundary.om4c $(R)/border-P.tsv Twelve.om4cap Twelve.om4c $(R)/trials-P.tsv
EXTRA := $(D)/terms $(D)/claims $(D)/data $(D)/pairs $(R)/keys.tsv $(D)/reports $(D)/pins

capsule: verify verifyCounts
	@cat PLAN.md TRANSFER.md plan.pin transfer.pin EDGE.md ENDPOINTS.md RANGE.md edge.pin endpoints.pin range.pin > $(D)/claims
	@cat $(R)/heights.tsv $(D)/raw $(D)/tables-P $(D)/tables-R > $(D)/data
	@cat $(D)/facts $(R)/wrong.tsv $(R)/order.tsv $(R)/transfer-order.tsv $(R)/predictions-R.tsv $(R)/recovery-R.tsv $(R)/outcomes-R.tsv $(R)/changed.tsv evidence/comparison.tsv $(D)/proof-counts $(R)/halo-P.tsv $(R)/halo-R.tsv $(R)/edge-P.tsv $(R)/edge-R.tsv $(R)/edge-order.tsv $(R)/edge-outcomes.tsv $(R)/edge-outcomes-R.tsv $(R)/border-R.tsv $(R)/exceptions-P.tsv $(R)/exceptions-R.tsv $(R)/last-E.tsv $(R)/last-F.tsv $(R)/last-P.tsv $(R)/last-R.tsv $(R)/endpoints-P.tsv $(R)/endpoints-R.tsv $(R)/endpoints-order.tsv $(R)/last-keys.tsv $(R)/trials-R.tsv $(R)/totals-P.tsv $(R)/totals-R.tsv $(R)/weights.tsv $(D)/schedule > $(D)/reports
	@cat logs/Linux-frozen.pin logs/Apple-frozen.pin logs/Linux-transfer.pin logs/Apple-transfer.pin logs/Linux-endpoints.pin logs/Apple-endpoints.pin > $(D)/pins
	@cat $(PROOF) $(KNOWN) $(FRESH) $(PAIRED) $(EXTRA) > $(D)/stream
	@$(LIMIT) $(D)/Anchor < $(D)/stream
	@shasum -a 256 $(D)/stream
	@$(LIMIT) $(D)/View H < $(D)/tables-P > $(D)/panels
	@$(LIMIT) $(D)/View T < $(R)/outcomes.tsv > $(D)/periods
	@cat view/start.html $(D)/panels view/middle.html $(D)/periods view/end.html > $(D)/reading.html
	@shasum -a 256 $(D)/reading.html
	@test "$$(shasum -a 256 < $(D)/reading.html | cut -d' ' -f1)" = d9c6b91332fa17a0aab8417840c264ac76fc4d8de101821f6226d192adb0a614

negative: capsule
	@sed '1s/^2[[:space:]]/4 /' $(D)/known > $(D)/bad
	$(call reject,wrong index,$(LIMIT) $(D)/forecast P < $(D)/bad,65)
	$(call reject,truncated input,head -1 $(D)/known | $(LIMIT) $(D)/forecast P,65)
	$(call reject,earlier frequencies,echo 27 | $(LIMIT) $(D)/sweep Z,66)
	$(call reject,beyond last frequencies,echo 52 | $(LIMIT) $(D)/sweep Z,65)
	@printf '22528\t0\n28672\t0\n34816\t500000000\n40960\t1000000000\n47104\t500000000\n53248\t0\n59392\t0\n' > $(D)/tent
	@printf '3\t2000000000\t0\t2000000000\n' > $(D)/basis
	@$(LIMIT) $(D)/observe T | cmp - $(D)/tent
	@$(LIMIT) $(D)/upperMore T | cmp - $(D)/tent
	@$(LIMIT) $(D)/mixture T | cmp - $(D)/basis
	@$(LIMIT) $(D)/pairMore T | cmp - $(D)/basis
	$(call reject,missing center,$(LIMIT) $(D)/observe X,89)
	$(call reject,missing center extended,$(LIMIT) $(D)/upperMore X,89)
	$(call reject,low frequency,printf '0\n28672000000000\t0\n' | $(LIMIT) $(D)/observe P,87)
	$(call reject,short band,printf '0\n28673000000000\t0\n' | $(LIMIT) $(D)/observe P,85)
	$(call reject,wrong ratio,$(LIMIT) $(D)/mixture X,88)
	$(call reject,wrong ratio extended,$(LIMIT) $(D)/pairMore X,88)
	$(call reject,short reading,head -1 $(D)/raw | $(LIMIT) $(D)/mixture P,65)
	$(call reject,previous block,{ echo 19; cat $(D)/low-list; } | $(LIMIT) $(D)/lowMore E,66)
	$(call reject,beyond last block,{ echo 31; cat $(D)/low-list; } | $(LIMIT) $(D)/lowMore F,65)
	@sed 's/390451437703070/390451437713070/' $(D)/tables-P > $(D)/bad
	$(call reject,altered tick totals,$(LIMIT) $(D)/assess M < $(D)/bad,84)
	$(call reject,extra data,cat $(D)/tables-P $(D)/raw | $(LIMIT) $(D)/assess S,65)
	@sed 's/1146900130/1146900131/g' $(D)/facts > $(D)/bad
	$(call reject,changed high error,$(LIMIT) $(D)/certify R < $(D)/bad,88)
	@sed 's/-6642649750/6642649750/g' $(D)/facts > $(D)/bad
	$(call reject,lost sign,$(LIMIT) $(D)/certify R < $(D)/bad,86)
	@sed '1s/338059706536633/338059706436633/' $(D)/pairs > $(D)/bad
	$(call reject,edited channel,$(LIMIT) $(D)/judge H < $(D)/bad,84)
	@sed '1s/^20609/20610/' $(R)/keys.tsv > $(D)/bad
	$(call reject,order of keys,cat $(D)/pairs $(D)/bad | $(LIMIT) $(D)/judge G,65)
	@sed '1s/[0-9]*$$/777/' $(R)/keys.tsv > $(D)/bad
	$(call reject,incorrect weight,cat $(D)/pairs $(D)/bad | $(LIMIT) $(D)/judge G,84)
	$(call reject,missing keys,$(LIMIT) $(D)/judge G < $(D)/pairs,65)
	$(call reject,unexpected keys,$(LIMIT) $(D)/judge H < $(D)/grade,65)
	@sed '/^19683[[:space:]]/s/1083038593/1083038592/' $(D)/tables-P > $(D)/bad
	$(call reject,altered central estimate,$(LIMIT) $(D)/View H < $(D)/bad,88)
	@sed '2s/10240/10239/' $(R)/outcomes.tsv > $(D)/bad
	$(call reject,changed total,$(LIMIT) $(D)/View T < $(D)/bad,89)
	$(call reject,wrong proof object,cat Bands.om4cap Known.om4c | $(LIMIT) $(D)/Anchor,61)
	$(call reject,short stream,cat $(PROOF) | $(LIMIT) $(D)/Anchor,60)
	$(call reject,extra bytes,cat $(D)/stream PLAN.md | $(LIMIT) $(D)/Anchor,60)
	$(call reject,wrong score stream,cat $(PROOF) $(KNOWN) Transfer.om4cap Transfer.om4c $(R)/recovery.tsv $(D)/facts | $(LIMIT) $(D)/Anchor,61)
	$(call reject,swapped forecasts,cat $(PROOF) $(KNOWN) $(FRESH) $(PAIRED) $(D)/terms $(D)/claims $(R)/heights.tsv $(D)/raw $(D)/tables-R $(D)/tables-P | $(LIMIT) $(D)/Anchor,61)
	$(call reject,changed order of pins,cat $(PROOF) $(KNOWN) $(FRESH) $(PAIRED) $(D)/terms $(D)/claims $(D)/data $(D)/pairs $(R)/keys.tsv $(D)/reports logs/Apple-frozen.pin logs/Linux-frozen.pin logs/Linux-transfer.pin logs/Apple-transfer.pin logs/Linux-endpoints.pin logs/Apple-endpoints.pin | $(LIMIT) $(D)/Anchor,61)
	$(call reject,short right context,cat $(D)/extended $(D)/h-P | $(LIMIT) $(D)/edgeFit P,65)
	$(call reject,original full-radius assumption,$(LIMIT) $(D)/edgeFirst P < $(D)/edgein-P,83)
	@sed '/^27690[[:space:]]/s/21147429021/21147429020/' $(R)/edge-P.tsv > $(D)/bad
	$(call reject,changed lower estimate,cat $(R)/transfer-P.tsv $(D)/bad $(R)/keys.tsv | $(LIMIT) $(D)/Border E,86)
	$(call reject,old lower block,{ echo 29; cat $(D)/low-list; } | $(LIMIT) $(D)/nextLow E,66)
	$(call reject,beyond higher block,{ echo 12; cat $(R)/heights.tsv; } | $(LIMIT) $(D)/nextHigh P,65)
	$(call reject,extra endpoint,$(LIMIT) $(D)/Endpoint X,86)
	$(call reject,extra endpoint amended,$(LIMIT) $(D)/Wide X,86)
	$(call reject,unamended last left calculation,$(LIMIT) $(D)/Endpoint P < $(D)/last/final-P,87)
	$(call reject,unamended last right calculation,$(LIMIT) $(D)/Endpoint R < $(D)/last/final-R,87)
	$(call reject,unrepresentable sum,$(LIMIT) $(D)/EndAudit X,89)
	$(call reject,leaked answers,$(LIMIT) $(D)/EndAudit H < $(D)/last/keyed,65)
	@sed '1s/[0-9]*$$/13/' $(R)/last-keys.tsv > $(D)/bad
	$(call reject,bad final keys,cat $(D)/last/paired $(D)/bad | $(LIMIT) $(D)/EndAudit G,84)
	@sed '2s/3385/3386/' $(D)/numbered > $(D)/bad
	$(call reject,bad total,$(LIMIT) $(D)/Totals R < $(D)/bad,88)

# LMFDB check is optional and never feeds the decoder.
compare: compile
	@test -f "$(PLATT)"
	@test "$$(shasum -a 256 < "$(PLATT)" | cut -d' ' -f1)" = c863a31880b7237f6eead16c174a8ced8c47c619d1d0f4e744cff4247e52ef47
	@{ cat evidence/heights.tsv; printf '0\t0\n'; cat "$(PLATT)"; } > $(D)/indexed
	@$(LIMIT) $(D)/checkBand V < $(D)/indexed > $(D)/comparison.tsv
	@cmp $(D)/comparison.tsv evidence/comparison.tsv
	@cat $(D)/comparison.tsv
	@sed '1s/^[0-9]*/28672000000001/' $(D)/indexed > $(D)/bad
	$(call reject,shifted first height,$(LIMIT) $(D)/checkBand V < $(D)/bad,85)
	@sed 's/^33887 /33888 /' $(D)/indexed > $(D)/bad
	$(call reject,incorrect index,$(LIMIT) $(D)/checkBand V < $(D)/bad,65)
profile: prepare
ifneq ($(shell uname -s),Darwin)
	@test "$$(sha256sum < "$(SEED)" | cut -d' ' -f1)" = 6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173
	@test "$$(sha256sum < "$(CAPCHECK)" | cut -d' ' -f1)" = fbd271c19c60fd82a5bffc2202e3c90c3dbe5066c309af929a30da2c14169ee1
	@test "$$(sha256sum < "$(CAPEXEC)" | cut -d' ' -f1)" = 21033293151d83c31acfcc131e26c625bd421d698567e415fb6afdbc967ea183
	@$(LIMIT) "$(SEED)" < "$(CAPCHECK)" > $(D)/cap_check
	@$(LIMIT) "$(SEED)" < "$(CAPEXEC)" > $(D)/cap_exec
	chmod 700 $(D)/cap_check $(D)/cap_exec
	@set -e; for n in Bands Known Transfer Counts Boundary Twelve; do \
	  $(LIMIT) $(D)/cap_check --check $$n.om4cap; \
	  $(LIMIT) $(D)/cap_exec --emit-om4c $$n.om4cap $(D)/$$n.om4c; \
	  $(LIMIT) $(D)/cap_exec --verify-om4c $(D)/$$n.om4c; cmp $(D)/$$n.om4c $$n.om4c; done
	@sed 's/^claim_tier=1/claim_tier=2/' Transfer.om4cap > $(D)/bad
	$(call reject,promoted results,$(LIMIT) $(D)/cap_check --check $(D)/bad,73)
	@sed 's/^self_cert=0/self_cert=1/' Bands.om4cap > $(D)/bad
	$(call reject,circular certificate,$(LIMIT) $(D)/cap_check --check $(D)/bad,76)
	@sed 's/claimed_hi=30848/claimed_hi=30849/;s/^claimed_domain_hi=30848/claimed_domain_hi=30849/' Transfer.om4cap > $(D)/bad
	$(call reject,extended claim,$(LIMIT) $(D)/cap_check --check $(D)/bad,74)
else
	@echo 'Apple verifies the exact capsule objects. The original profile encoder runs on Linux ARM64.'
endif
