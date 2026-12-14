# Host build and byte comparisons. All mathematical operations, the two
# arithmetic keys and both verifiers run in seeded Omega.
.DEFAULT_GOAL := check
.NOTPARALLEL:
.PHONY: check replay references inspect proof assemble compile prepare profile verify
.PHONY: fast full external negative reconstruct bind predictions scores audit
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
BASE := ../waves.om
W4 := $(MV)/seed/ng/om3/witness.om
SHA := ../om34/five/fiveBind.om
LEGACY := ../evidence/waves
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
ROOT := 346e4db0528035c76c1edbfa62efe747970694783cdb119d8815fd09289e4f70
UNITS := wide reference window reverse grade stability extend neighbors study diagnose bind view
S16 := 0 1 2 3 4 5 6 7
S32 := $(S16) 8 9
MORE := 10 11 12 13 14 15
Z := 15 16 17 18 19 20 21 22 23 24 25 26 27
R := $(D)/rows
EXTRA := $(D)/extra
PROOF := Window.om4cap Window.om4c $(D)/Window.omev2 $(D)/goals proofs/Window.evp
DATA := Neighbors.om4cap Neighbors.om4c $(R)/local-report.tsv NEIGHBORS.md
MODE_check := fast
MODE_replay := full
MODE_inspect := audit
MODE_references := external
MODE_proof := verify

check replay inspect references proof:
	@set -e; mkdir -p build; d=$$(mktemp -d build/run.XXXXXXXX); \
	  echo "Directory $$d"; $(MAKE) --no-print-directory $(MODE_$@) D="$$d"

fast: scores bind negative profile
	@echo 'PASS native keys, both prediction orders, margin and leakage checks, proof, OM-4 and controls'
full: fast reconstruct predictions
	@echo 'PASS full search extension and all three prediction replays. Physical GPU NOT_RUN.'

prepare:
	@test -n "$(D)" && test -d "$(D)"
	mkdir -p $(R) $(EXTRA)
	@test "$$(shasum -a 256 < "$(BASE)" | cut -d' ' -f1)" = 91e729e12059f8bcc24f52c57ed29dc63972e5be694b095183614d4b3ad06acf
	@test "$$(shasum -a 256 < "$(W4)" | cut -d' ' -f1)" = 20677ccd9cfeeb1c7c3f25c19d9e03781b4813bda4c6bfe59211a3c3b300334f
	@test "$$(shasum -a 256 < "$(SHA)" | cut -d' ' -f1)" = 23356f33a5dd5e1bc06f2d7f075f06239ad9a779f01e8501f703b128b1edd184
	@test "$$(shasum -a 256 < "$(LEGACY)/search.tsv" | cut -d' ' -f1)" = 362202457fa3f1cd847eefa65152c6c0dd2426567f6abf315b53a038a94e3ee6
	@set -e; for f in plan.pin extension.pin neighbors.pin; do tail -n +2 $$f | shasum -a 256 -c -; done

# The slices below are complete Omega declarations or routines. Verify both
# their original files and the resulting units, including unused helper text.
assemble: prepare
	@set -e; { sed -n '1,9p;11,13p;16,18p;20,22p;31,35p' "$(BASE)"; \
	  sed -n '1,7p' wide.om; \
	  sed -n '36,279p;372,387p;765,777p;779,872p;890,943p' "$(BASE)"; \
	  sed -n '8,$$p' wide.om; } > $(D)/wide.om
	@set -e; { sed -n '1,5p;7,9p' "$(BASE)"; \
	  sed -n '1,4p' reference.om; \
	  cat input.om; \
	  sed -n '139,242p;372,387p;404,428p;1033,1089p' "$(BASE)"; \
	  sed -n '5,$$p' reference.om; } > $(D)/reference.om
	@set -e; { sed -n '1,20p;22,29p;31,35p' "$(BASE)"; \
	  sed -n '96,98p' "$(W4)"; \
	  sed -n '1,8p' window.om; \
	  cat profile.om; \
	  sed -n '36,242p;312,322p;372,387p;453,549p' "$(BASE)"; \
	  sed -n '185,214p' "$(W4)"; \
	  sed -n '9,$$p' window.om; } > $(D)/window.om
	@set -e; { sed -n '1,20p;22,29p;31,35p' "$(BASE)"; \
	  sed -n '1,8p' window.om; \
	  sed -n '1,6p' reverse.om; \
	  cat profile.om; \
	  sed -n '36,242p;312,322p;372,387p;765,855p' "$(BASE)"; \
	  sed -n '/^fn loadBand /,/^end$$/p' window.om; \
	  sed -n '7,$$p' reverse.om; } > $(D)/reverse.om
	@set -e; { sed -n '1,5p;7,9p;31,35p' "$(BASE)"; \
	  sed -n '1,13p' grade.om; \
	  sed -n '1,4p' profile.om; \
	  cat input.om; \
	  sed -n '5,$$p' profile.om; \
	  sed -n '36,57p;139,242p;312,322p;372,387p;606,612p' "$(BASE)"; \
	  sed -n '/^fn nano /,/^end$$/p' window.om; \
	  sed -n '14,$$p' grade.om; } > $(D)/grade.om
	@set -e; { sed -n '1,9p' "$(BASE)"; \
	  sed -n '1,6p' stability.om; \
	  cat profile.om; \
	  sed -n '120,242p;372,387p' "$(BASE)"; \
	  sed -n '/^fn nano /,/^end$$/p' window.om; \
	  sed -n '7,$$p' stability.om; } > $(D)/stability.om
	@set -e; { sed -n '1,20p;22,29p;31,35p' "$(BASE)"; \
	  sed -n '96,98p' "$(W4)"; \
	  sed -n '1,8p' window.om; \
	  sed -n '1,6p' reverse.om; \
	  cat profile.om; \
	  sed -n '36,242p;312,322p;372,387p;765,855p' "$(BASE)"; \
	  sed -n '185,214p' "$(W4)"; \
	  sed -n '9,/^fn checkBand /{ /^fn checkBand /!p; }' window.om; \
	  sed -n '7,/^fn main /{ /^fn main /!p; }' reverse.om; \
	  cat extend.om; } > $(D)/extend.om
	@set -e; { sed -n '1,5p;7,10p;31,35p' "$(BASE)"; \
	  sed -n '5,8p' window.om; \
	  sed -n '1,8p' neighbors.om; \
	  sed -n '1,4p' profile.om; \
	  cat input.om; \
	  sed -n '5,$$p' profile.om; \
	  sed -n '36,119p;139,242p;312,322p;372,387p' "$(BASE)"; \
	  sed -n '1,8p' extend.om; \
	  sed -n '/^fn configure /,/^end$$/p; /^fn nano /,/^end$$/p' window.om; \
	  sed -n '9,$$p' neighbors.om; } > $(D)/neighbors.om
	@set -e; { sed -n '1,5p;7,9p;31,35p' "$(BASE)"; \
	  sed -n '1,13p' grade.om; \
	  sed -n '1,4p' profile.om; \
	  cat input.om; \
	  sed -n '5,$$p' profile.om; \
	  sed -n '36,57p;139,242p;312,322p;372,387p;606,612p' "$(BASE)"; \
	  sed -n '/^fn nano /,/^end$$/p' window.om; \
	  sed -n '1,8p' extend.om; \
	  sed -n '14,/^fn main /{ /^fn main /!p; }' grade.om; \
	  cat study.om; } > $(D)/study.om
	@set -e; { sed -n '1,5p;7,10p;31,35p' "$(BASE)"; \
	  sed -n '5,8p' window.om; \
	  sed -n '1,9p' diagnose.om; \
	  sed -n '1,4p' profile.om; \
	  cat input.om; \
	  sed -n '5,$$p' profile.om; \
	  sed -n '36,119p;139,242p;312,322p;372,387p;606,612p' "$(BASE)"; \
	  sed -n '1,8p' extend.om; \
	  sed -n '/^fn configure /,/^end$$/p' window.om; \
	  sed -n '/^fn title /,/^end$$/p' grade.om; \
	  sed -n '/^fn sinc /,/^end$$/p; /^fn influence /,/^end$$/p' neighbors.om; \
	  sed -n '10,$$p' diagnose.om; } > $(D)/diagnose.om
	@set -e; { sed -n '1,14p' "$(SHA)"; \
	  sed -n '1,16p' bind.om; \
	  sed -n '23,199p' "$(SHA)"; \
	  sed -n '17,$$p' bind.om; } > $(D)/bind.om
	@set -e; { sed -n '1,9p;31,35p' "$(BASE)"; sed '/^fn html /,$$d' view.om; \
	  sed -n '36,57p;120,242p;312,322p;372,387p;606,612p' "$(BASE)"; \
	  sed -n '/^fn html /,$$p' view.om; } > $(D)/view.om
	cd $(D) && shasum -a 256 -c ../../assembled.sha256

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

verify: prepare
	@shasum -a 256 < "$(EV_BIN)/evidentia_store"
	@shasum -a 256 < "$(EV_BIN)/evidentia_kernel_v2"
	@test "$$(shasum -a 256 < "$(EV)/specs/native/induction.evp" | cut -d' ' -f1)" = ab7d685d5b12ed88f57867b5562a8da31d7a8074da117dd634a582273a5a7009
	@test "$$(shasum -a 256 < "$(EV)/specs/native/arithmetic.evp" | cut -d' ' -f1)" = 65aef100cb242fa8ae9fec2dafc44ec418926ca8982005af8cb47aa9649aa8c3
	@cat "$(EV)/specs/native/induction.evp" "$(EV)/specs/native/arithmetic.evp" proofs/Window.evp > $(D)/terms
	@$(STORE) author $(D)/terms $(D)/Window.omev2
	@$(KERNEL) $(D)/Window.omev2 --no-axioms --require-root $(ROOT)
	cmp $(D)/Window.omev2 proofs/Window.omev2
	@$(STORE) goals $(D)/Window.omev2 > $(D)/goals
	cmp $(D)/goals proofs/goals.txt
	test "$$(grep -c '^goal ' $(D)/goals)" = 34
	@set -e; for t in NoMargin BadRamp FalseProjection; do \
	  $(STORE) author proofs/$$t.evp $(D)/$$t.obj $(D)/Window.omev2; \
	  rc=0; $(KERNEL) $(D)/$$t.obj --no-axioms || rc=$$?; echo "$$t exit=$$rc"; test $$rc = 76; done

# Reconstruct the original byte streams from the existing public prefixes.
# All prediction hashes are checked before computing the arithmetic keys.
scores: compile
	head -n 16384 $(LEGACY)/search.tsv > $(R)/search
	cat $(LEGACY)/search.tsv evidence/heights.tsv > $(D)/all
	head -n 32768 $(D)/all > $(R)/search32
	test "$$(shasum -a 256 < $(R)/search32 | cut -d' ' -f1)" = c95f98c36e707d8de28a7644c425bb1c5129b91a1de234654e0c0907aafd9181
	cat $(LEGACY)/taper.tsv evidence/average-more.tsv > $(R)/A.tsv
	cp evidence/P.tsv evidence/R.tsv evidence/window.tsv evidence/reverse.tsv evidence/local-P.tsv evidence/local-R.tsv $(R)/
	cat evidence/window.tsv evidence/E.tsv > $(R)/full.tsv
	cat evidence/reverse.tsv evidence/F.tsv > $(R)/back.tsv
	@{ echo 0; cat $(R)/search; } | $(LIMIT) $(D)/window B > $(R)/caps.tsv
	@{ echo 0; cat $(R)/search32; } | $(LIMIT) $(D)/window C >> $(R)/caps.tsv
	cmp $(R)/caps.tsv evidence/caps.tsv
	@set -e; for f in Linux-freeze Linux-extended Apple-extended Linux-local Apple-local; do \
	  tail -n +2 logs/$$f.pin | (cd $(R) && shasum -a 256 -c -); done
	@mkdir -p $(R)/evidence
	@cp $(R)/P.tsv $(R)/A.tsv $(R)/evidence/
	@tail -n +2 logs/Apple-first.pin | (cd $(R) && shasum -a 256 -c -)
	@cat $(R)/P.tsv $(R)/R.tsv | $(LIMIT) $(D)/grade R > $(R)/compare.tsv
	@cat $(R)/window.tsv $(R)/reverse.tsv | $(LIMIT) $(D)/grade U > $(R)/compare32.tsv
	@cat $(R)/full.tsv $(R)/back.tsv | $(LIMIT) $(D)/study W > $(R)/compareFull.tsv
	@cat $(R)/full.tsv $(R)/local-P.tsv | $(LIMIT) $(D)/study V > $(R)/same.tsv
	@cat $(R)/local-P.tsv $(R)/local-R.tsv | $(LIMIT) $(D)/study H > $(R)/compareLocal.tsv
	@$(LIMIT) $(D)/stability S < $(R)/P.tsv > $(R)/stability.tsv
	@$(LIMIT) $(D)/stability W < $(R)/window.tsv >> $(R)/stability.tsv
	@set -e; for f in compare compare32 compareFull same compareLocal stability; do cmp $(R)/$$f.tsv evidence/$$f.tsv; done
	@$(LIMIT) $(D)/study T > $(R)/key
	@$(LIMIT) $(D)/study S > $(R)/sieve
	cmp $(R)/key $(R)/sieve
	cat $(LEGACY)/labels.tsv evidence/labels-more.tsv | cmp - $(R)/key
	head -n 8191 $(R)/key > $(R)/small
	head -n 10239 $(R)/key > $(R)/medium
	@$(LIMIT) $(D)/grade T > $(R)/trial16
	@$(LIMIT) $(D)/grade S > $(R)/sieve16
	@$(LIMIT) $(D)/grade D > $(R)/trial32
	@$(LIMIT) $(D)/grade B > $(R)/sieve32
	cmp $(R)/small $(R)/trial16
	cmp $(R)/small $(R)/sieve16
	cmp $(R)/medium $(R)/trial32
	cmp $(R)/medium $(R)/sieve32
	@cat $(R)/P.tsv $(R)/small | $(LIMIT) $(D)/grade G > $(R)/detail.tsv
	@cat $(R)/A.tsv $(R)/small | $(LIMIT) $(D)/grade A > $(R)/prior.tsv
	@cat $(R)/window.tsv $(R)/medium | $(LIMIT) $(D)/grade W > $(R)/detail32.tsv
	@cat $(R)/local-P.tsv $(R)/key | $(LIMIT) $(D)/study G > $(R)/local-report.tsv
	@cat $(R)/local-P.tsv $(R)/key | $(LIMIT) $(D)/diagnose D > $(R)/leakage.tsv
	@cat $(R)/local-P.tsv $(R)/key | $(LIMIT) $(D)/diagnose E > $(R)/examples.tsv
	@set -e; for f in detail prior detail32 local-report leakage examples; do cmp $(R)/$$f.tsv evidence/$$f.tsv; done
	@cd $(R) && shasum -a 256 key detail.tsv detail32.tsv local-report.tsv compareLocal.tsv leakage.tsv stability.tsv

bind: scores verify
	cat $(PROOF) $(DATA) > $(D)/stream
	@$(LIMIT) $(D)/bind < $(D)/stream
	@shasum -a 256 $(D)/stream

	@cat $(R)/local-P.tsv $(R)/key | $(LIMIT) $(D)/view H > $(D)/gallery
	@test "$$(shasum -a 256 < $(D)/gallery | cut -d' ' -f1)" = 30858b744e26b2ae59e441fc96f55c84aa48332685de2e4d6bd0e8fefdc7a8fc
	@cat view/start.html $(D)/gallery view/end.html > $(D)/reading.html
	@shasum -a 256 $(D)/reading.html

# A failed command counts only if the exit value matches.
define reject
@set -e; rc=0; $(2) > $(D)/out 2>&1 || rc=$$?; echo "$(1) exit=$$rc"; test "$$rc" = "$(3)"
endef

negative: bind
	@$(LIMIT) $(D)/window T > $(D)/out
	@printf '9\t4500000000000\n' | cmp - $(D)/out
	@$(LIMIT) $(D)/reverse T > $(D)/out
	@printf '9\n' | cmp - $(D)/out
	@$(LIMIT) $(D)/stability T > $(D)/out
	@printf '346573590499\t346573590500\n' | cmp - $(D)/out
	@$(LIMIT) $(D)/neighbors T > $(D)/out
	@printf '2\t2000000000\n' | cmp - $(D)/out
	$(call reject,missing rows,echo 0 | $(LIMIT) $(D)/window P,65)
	$(call reject,bad search block,echo 29 | $(LIMIT) $(D)/wide Z,65)
	$(call reject,old search block,echo 13 | $(LIMIT) $(D)/wide Z,66)
	$(call reject,bad width,$(LIMIT) $(D)/window X,78)
	$(call reject,reversed ramp,$(LIMIT) $(D)/reverse X,78)
	$(call reject,insufficient slack,$(LIMIT) $(D)/stability X,89)
	$(call reject,changed neighbor,$(LIMIT) $(D)/neighbors X,88)
	@{ echo 9; cat $(R)/search32; } > $(D)/bad
	$(call reject,old extension block,$(LIMIT) $(D)/extend E < $(D)/bad,66)
	@{ echo 0; sed '1s/14134725142/14134725143/' $(R)/search; } > $(D)/bad
	$(call reject,changed first height,$(LIMIT) $(D)/window P < $(D)/bad,85)
	@{ echo 0; head -n 1 $(R)/search; cat $(R)/search; } > $(D)/bad
	$(call reject,repeated height,$(LIMIT) $(D)/window P < $(D)/bad,87)
	@sed '1s/1608/1607/' $(R)/P.tsv > $(D)/bad
	$(call reject,changed multiple,cat $(D)/bad $(R)/small | $(LIMIT) $(D)/grade G,86)
	@sed '1s/1608	0/1608	1/' $(R)/P.tsv > $(D)/bad
	$(call reject,wrong cap,cat $(D)/bad $(R)/small | $(LIMIT) $(D)/grade G,86)
	@sed '1s/693147352/693147353/' $(R)/P.tsv > $(D)/bad
	$(call reject,wrong tick difference,cat $(D)/bad $(R)/small | $(LIMIT) $(D)/grade G,86)
	@sed '1s/693147352/693147393/' $(R)/R.tsv > $(D)/bad
	$(call reject,other sum,cat $(R)/P.tsv $(D)/bad | $(LIMIT) $(D)/grade R,88)
	@sed '1s/693147181/693147182/' $(R)/small > $(D)/bad
	$(call reject,wrong log,cat $(R)/P.tsv $(D)/bad | $(LIMIT) $(D)/grade G,84)
	@sed '1s/693147181/693147182/' $(R)/key > $(D)/bad
	$(call reject,wrong neighbor log,cat $(R)/local-P.tsv $(D)/bad | $(LIMIT) $(D)/study G,84)
	$(call reject,wrong chart key,cat $(R)/local-P.tsv $(D)/bad | $(LIMIT) $(D)/view H,84)
	$(call reject,wrong diagnosis key,cat $(R)/local-P.tsv $(D)/bad | $(LIMIT) $(D)/diagnose D,84)
	@sed '1s/693147198/0/' $(R)/local-R.tsv > $(D)/bad
	$(call reject,changed decision,cat $(R)/local-P.tsv $(D)/bad | $(LIMIT) $(D)/study H,89)
	$(call reject,changed observation,cat $(R)/full.tsv $(D)/bad | $(LIMIT) $(D)/study V,86)
	@sed '1s/^range/Range/' $(R)/local-report.tsv > $(D)/bad
	@cat $(PROOF) Neighbors.om4cap Neighbors.om4c $(D)/bad NEIGHBORS.md > $(D)/sub
	$(call reject,altered report,$(LIMIT) $(D)/bind < $(D)/sub,61)
	@cat Window.om4cap Neighbors.om4c > $(D)/sub
	$(call reject,other capsule,$(LIMIT) $(D)/bind < $(D)/sub,61)
	@cp $(D)/stream $(D)/sub
	@printf '\000' | dd of=$(D)/sub bs=1 seek=1541 conv=notrunc 2>/dev/null
	$(call reject,changed proof,$(LIMIT) $(D)/bind < $(D)/sub,61)
	$(call reject,truncated binding,$(LIMIT) $(D)/bind < Window.om4cap,60)
	@{ cat $(D)/stream; printf x; } > $(D)/sub
	$(call reject,trailing byte,$(LIMIT) $(D)/bind < $(D)/sub,60)

profile: prepare
ifneq ($(shell uname -s),Darwin)
	@test "$$(sha256sum < "$(SEED)" | cut -d' ' -f1)" = 6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173
	@test "$$(sha256sum < "$(CAPCHECK)" | cut -d' ' -f1)" = fbd271c19c60fd82a5bffc2202e3c90c3dbe5066c309af929a30da2c14169ee1
	@test "$$(sha256sum < "$(CAPEXEC)" | cut -d' ' -f1)" = 21033293151d83c31acfcc131e26c625bd421d698567e415fb6afdbc967ea183
	@$(LIMIT) "$(SEED)" < "$(CAPCHECK)" > $(D)/cap_check
	@$(LIMIT) "$(SEED)" < "$(CAPEXEC)" > $(D)/cap_exec
	chmod 700 $(D)/cap_check $(D)/cap_exec
	@set -e; for n in Window Neighbors; do \
	  $(LIMIT) $(D)/cap_check --check $$n.om4cap; \
	  $(LIMIT) $(D)/cap_exec --emit-om4c $$n.om4cap $(D)/$$n.om4c; \
	  $(LIMIT) $(D)/cap_exec --verify-om4c $(D)/$$n.om4c; cmp $(D)/$$n.om4c $$n.om4c; done
	@sed 's/^claim_tier=1/claim_tier=2/' Neighbors.om4cap > $(D)/bad
	$(call reject,promoted results,$(LIMIT) $(D)/cap_check --check $(D)/bad,73)
	@sed 's/^self_cert=0/self_cert=1/' Window.om4cap > $(D)/bad
	$(call reject,circular certificate,$(LIMIT) $(D)/cap_check --check $(D)/bad,76)
	@sed 's/claimed_hi=15360/claimed_hi=15361/;s/^claimed_domain_hi=15360/claimed_domain_hi=15361/' Neighbors.om4cap > $(D)/bad
	$(call reject,extended claim,$(LIMIT) $(D)/cap_check --check $(D)/bad,74)
else
	@echo 'Apple verifies both exact capsule objects. The original profile encoder runs on Linux ARM64.'
endif

reconstruct: compile
	@set -e; for p in 14 $(Z); do \
	  echo "Search block $$p"; echo $$p | $(LIMIT) $(D)/wide Z > $(EXTRA)/z$$p; done
	tail -n 1266 $(LEGACY)/search.tsv | cmp - $(EXTRA)/z14
	cat $(addprefix $(EXTRA)/z,$(Z)) > $(EXTRA)/heights.tsv
	cmp $(EXTRA)/heights.tsv evidence/heights.tsv

# No generated label file is supplied to any of these instructions.
predictions: scores reconstruct
	@set -e; for mode in P A R; do \
	  tool=window; if test "$$mode" = R; then tool=reverse; fi; \
	  echo "16384 heights, mode $$mode"; \
	  for p in $(S16); do { echo $$p; cat $(R)/search; } | $(LIMIT) $(D)/$$tool $$mode > $(EXTRA)/p$$p; done; \
	  cat $(addprefix $(EXTRA)/p,$(S16)) > $(EXTRA)/$$mode.tsv; cmp $(R)/$$mode.tsv $(EXTRA)/$$mode.tsv; done
	@set -e; for tool in window reverse; do \
	  echo "32768 heights, $$tool"; \
	  for p in $(S32); do { echo $$p; cat $(R)/search32; } | $(LIMIT) $(D)/$$tool W > $(EXTRA)/p$$p; done; \
	  cat $(addprefix $(EXTRA)/p,$(S32)) > $(EXTRA)/$$tool.tsv; cmp $(R)/$$tool.tsv $(EXTRA)/$$tool.tsv; done
	@set -e; for mode in E F; do \
	  echo "Neighbor extension, mode $$mode"; \
	  for p in $(MORE); do { echo $$p; cat $(R)/search32; } | $(LIMIT) $(D)/extend $$mode > $(EXTRA)/p$$p; done; \
	  cat $(addprefix $(EXTRA)/p,$(MORE)) > $(EXTRA)/$$mode.tsv; cmp evidence/$$mode.tsv $(EXTRA)/$$mode.tsv; done
	cat $(EXTRA)/window.tsv $(EXTRA)/E.tsv > $(EXTRA)/full
	cmp $(EXTRA)/full $(R)/full.tsv
	@set -e; for mode in P R; do \
	  echo "Neighbor reconstruction, mode $$mode"; \
	  $(LIMIT) $(D)/neighbors $$mode < $(EXTRA)/full > $(EXTRA)/local-$$mode.tsv; \
	  cmp $(EXTRA)/local-$$mode.tsv evidence/local-$$mode.tsv; done
	@cd $(EXTRA) && shasum -a 256 *.tsv

# Supply data as files. No references or network are used by make replay.
external: compile
	@test -s "$(PLATT)" && test -s "$(ODLYZKO)"
	@head -n 32768 "$(ODLYZKO)" > $(D)/od
	@test "$$(shasum -a 256 < $(D)/od | cut -d' ' -f1)" = 26c284c1bcac87485a2ce537e78fba4d9c538016cdd986995c4a844c004f0e84
	@test "$$(shasum -a 256 < "$(PLATT)" | cut -d' ' -f1)" = 139e6452f7afad6c0769780662319e08e409e9a65b6b6a61f817bc51a5c43004
	cat $(LEGACY)/search.tsv evidence/heights.tsv > $(D)/all
	head -n 32768 $(D)/all > $(R)/search32
	@cat $(R)/search32 "$(PLATT)" | $(LIMIT) $(D)/reference V > $(D)/platt
	@cat $(R)/search32 $(D)/od | $(LIMIT) $(D)/reference Y > $(D)/odlyzko
	cmp $(D)/platt evidence/platt32.tsv
	cmp $(D)/odlyzko evidence/od32.tsv
	cat $(D)/platt $(D)/odlyzko
	@sed '1s/^1 /2 /' "$(PLATT)" > $(D)/bad
	$(call reject,wrong table index,cat $(R)/search32 $(D)/bad | $(LIMIT) $(D)/reference V,65)
	@sed '1s/^14134725142/14134725149/' $(R)/search32 > $(D)/bad
	$(call reject,wrong table height,cat $(D)/bad "$(PLATT)" | $(LIMIT) $(D)/reference V,85)
