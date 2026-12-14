# Offline replay of the thermal search. No target here can reach a device.
.DEFAULT_GOAL := usage
.NOTPARALLEL:
.PHONY: usage replay one next negative
B := ../build
C := ../../build/characters
V ?= $(B)/tcDry
T := build/tcTherm
K := $(B)/code
OUT := build/replay
REFERENCE ?= ../../evidence/waves/search.tsv
CUR := $(OUT)/r$(ID)
ROUND := 0-1 1-2 2-3 3-4 4-5 5-6 6-7 7-8 8-9 9-10 10-11 11-12
REC := $(MAKE) -s --no-print-directory
usage:
	@echo 'Build the parent units first. See README.md for make mac check certify and make linux check certify.'

replay: | build
	test "$$(shasum -a 256 < $(K) | cut -d' ' -f1)" = "4ccc9d00c9b7773fcdd146fbce8de2536d15f2ea684d6d480677925ac6593068"
	mkdir -p $(OUT)
	printf '0\t0\t0\n' > $(OUT)/r0.state
	$(foreach p,$(ROUND),$(REC) one ID=$(firstword $(subst -, ,$(p))) NEXT=$(lastword $(subst -, ,$(p))) && ) true
	cat $(foreach p,$(ROUND),$(OUT)/r$(firstword $(subst -, ,$(p))).grid) > $(OUT)/grids.tsv
	cat $(foreach p,$(ROUND),$(OUT)/r$(lastword $(subst -, ,$(p))).state) > $(OUT)/path.tsv
	head -2 $(REFERENCE) > $(OUT)/comparison.tsv
	cat $(OUT)/r12.state $(OUT)/comparison.tsv | $(T) C > $(OUT)/match.tsv
	cat $(OUT)/match.tsv
	$(REC) negative
	@shasum -a 256 $(OUT)/grids.tsv $(OUT)/path.tsv $(OUT)/match.tsv

one:
	$(T) B < $(CUR).state > $(CUR).tsv
	cat $(K) $(CUR).tsv > $(CUR).input
	$(B)/tcDry D < $(CUR).input > $(CUR).frame
	$(V) D < $(CUR).input | cmp - $(CUR).frame
	$(B)/tcPacket < $(CUR).frame
	$(B)/tcDry S < $(CUR).input > $(CUR).raw
	$(B)/tcDry P < $(CUR).input > $(CUR).digits
	$(C) transform < $(CUR).digits > $(CUR).planes
	cat $(CUR).input $(CUR).raw | $(V) U | cmp - $(CUR).planes
	cat $(CUR).input $(CUR).raw | $(V) T > $(CUR).returned
	$(C) transform < $(CUR).tsv | cmp - $(CUR).returned
	$(C) invert < $(CUR).returned | cmp - $(CUR).tsv
	$(REC) next
	@shasum -a 256 $(CUR).input $(CUR).raw

next:
	cat $(CUR).state $(CUR).returned | $(T) S > $(CUR).grid
	cat $(CUR).state $(CUR).returned | $(T) N > $(OUT)/r$(NEXT).state
	cat $(OUT)/r$(NEXT).state

negative:
	printf '0\t0\t1\n' | $(T) B >/dev/null; test $$? = 66
	printf '10\t2000000000000\t1000000000000\n' | $(T) B >/dev/null; test $$? = 66
	printf '12\t0\t0\n' | $(T) B >/dev/null; test $$? = 65
	cat $(OUT)/r1.input $(OUT)/r0.raw | $(V) T >/dev/null; test $$? = 94
	cp $(OUT)/r0.raw $(OUT)/bad
	printf '\001' | dd of=$(OUT)/bad bs=1 seek=0 conv=notrunc 2>/dev/null
	cat $(OUT)/r0.input $(OUT)/bad | $(V) T >/dev/null; test $$? = 94
	cat $(OUT)/r11.state $(OUT)/r0.returned | $(T) N >/dev/null; test $$? = 88
	{ cat $(OUT)/r12.state; tail -1 $(OUT)/comparison.tsv; head -1 $(OUT)/comparison.tsv; } | $(T) C >/dev/null; test $$? = 92
	@echo 'PASS mismatched catalog, altered state, reversed centers, invalid stage, stale response, damaged sum and incorrect confirmation rejected'

ROOT := 552d40264f953d1a46764ac8a65b5c630b007561cc1c47438081df011461d6da
UNITS := tcTherm heatView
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

prepare: | build
	head -c 2880 THERMAL-PLAN.md > build/THERMAL-PLAN.md
	head -n 1 thermal-plan.pin > build/plan.sha256
	cd build && shasum -a 256 -c plan.sha256
	cp tcTherm.om heatView.om build/
	shasum -a 256 tcTherm.om heatView.om

.PHONY: check
check: replay
	cmp $(OUT)/grids.tsv evidence/grids.tsv
	cmp $(OUT)/path.tsv evidence/path.tsv
	cmp $(OUT)/match.tsv evidence/match.tsv
	cat $(OUT)/grids.tsv $(OUT)/path.tsv | build/heatView > $(OUT)/view.html
	cat view/start.html $(OUT)/view.html view/end.html > build/thermal.html
	shasum -a 256 build/thermal.html
	{ cat $(OUT)/grids.tsv; sed '1s/1400000000000/1300000000000/' $(OUT)/path.tsv; } | build/heatView >/dev/null; test $$? = 71
	sed '1s/^0/1/' $(OUT)/grids.tsv | build/heatView > /dev/null; test $$? = 67
	@echo 'PASS two paths, grid, late comparison, display, damaged order and off-minimum controls'

proof:
	test -n "$(CERT)"
	cat "$(EV)/specs/native/induction.evp" "$(EV)/specs/native/arithmetic.evp" proofs/Thermal.evp > $(CERT)/src
	$(STORE) author $(CERT)/src $(CERT)/Thermal.omev2
	cmp proofs/Thermal.omev2 $(CERT)/Thermal.omev2
	$(KERNEL) $(CERT)/Thermal.omev2 --no-axioms --require-root $(ROOT)
	$(STORE) author proofs/WrongScale.evp $(CERT)/bad $(CERT)/Thermal.omev2
	$(KERNEL) $(CERT)/bad --no-axioms; test $$? = 76
	@echo 'PASS the cleared thermal identities and rejection of the false denominator'
