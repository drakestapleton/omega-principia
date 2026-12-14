# Seeded Omega programs. The default target prints help. No target submits to a device.
.DEFAULT_GOAL := help
B := build
C := ../build/characters
A := ../evidence/waves
OMC ?= ./omc
MAC_OMC ?= $(HOME)/.local/bin/omc
PIN := 34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3
KERNEL := 4ccc9d00c9b7773fcdd146fbce8de2536d15f2ea684d6d480677925ac6593068
EV ?= $(HOME)/workspace/omega-evidentia
EV_BIN ?= $(EV)/build
DIGIT_ROOT := 745bbaaa959d395bf4b68ffd1e95e059885cc2528b649af6723e9269653c0f9b
LEAN := lean +leanprover/lean4:v4.32.0 -j2
UNITS := tcEmit tcPacket tcDry tcZeta
SEQ := aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as at au av aw ax ay az ba bb bc
R := $(B)/tcDry
V ?= $(R)
Z := $(B)/tcZeta
X := $(B)/$(ID)
LIMIT ?=
.PHONY: help prepare mac linux one-mac one-linux check check-linux batch negative
.PHONY: proof certify digit-data assemble

help:
	@echo "See README.md for the parent build and platform checks."

$(B):
	mkdir -p $(B)

assemble: | $(B)
	cat matrix.om dry.om > $(B)/tcDry.om
	cat matrix.om launch.om > $(B)/tcLive.om
	cp tcEmit.om tcPacket.om tcZeta.om $(B)/
	shasum -a 256 $(B)/*.om

mac: assemble
	@echo "target a64macos"
	shasum -a 256 < "$(MAC_OMC)"
	$(foreach unit,$(UNITS),$(MAKE) --no-print-directory one-mac UNIT=$(unit) && ) true

one-mac:
	{ printf 'target a64macos\n'; cat $(B)/$(UNIT).om; } > $(B)/$(UNIT).mac
	"$(MAC_OMC)" < $(B)/$(UNIT).mac > $(B)/$(UNIT).new
	chmod 700 $(B)/$(UNIT).new
	codesign --force -s - $(B)/$(UNIT).new
	mv $(B)/$(UNIT).new $(B)/$(UNIT)
	codesign --verify --strict $(B)/$(UNIT)
	shasum -a 256 $(B)/$(UNIT).mac $(B)/$(UNIT)

linux: assemble
	@echo "target Linux ARM64, omega-mv 6c562dd1f7ab01fd9a2638e74a7330ec4c941ad8"
	sha256sum < "$(OMC)"
	test "$$(sha256sum < "$(OMC)" | cut -d' ' -f1)" = "$(PIN)"
	$(foreach unit,$(UNITS) tcLive,$(MAKE) --no-print-directory one-linux UNIT=$(unit) && ) true

one-linux:
	"$(OMC)" < $(B)/$(UNIT).om > $(B)/$(UNIT).new
	chmod 700 $(B)/$(UNIT).new
	mv $(B)/$(UNIT).new $(B)/$(UNIT)
	sha256sum $(B)/$(UNIT)

prepare:
	test -x $(C)
	$(B)/tcEmit E > $(B)/code
	test "$$(shasum -a 256 < $(B)/code | cut -d' ' -f1)" = "$(KERNEL)"
	shasum -a 256 $(B)/code
	$(B)/tcEmit X > $(B)/mutant
	cp examples/basis.tsv $(B)/basis
	$(LIMIT) $(Z) B < $(A)/search.tsv > $(B)/blocks
	split -l 144 $(B)/blocks $(B)/bin-
	shasum -a 256 $(B)/blocks

# Every batch checks a software warp evaluation, integer reference, digit planes,
# independent inverse and frame. The Linux client can validate saved output.
batch:
	cat $(B)/code $(X) > $(X).input
	$(R) D < $(X).input > $(X).frame
	$(V) D < $(X).input | cmp - $(X).frame
	$(B)/tcPacket < $(X).frame
	$(R) S < $(X).input > $(X).raw
	$(R) P < $(X).input > $(X).digits
	$(C) transform < $(X).digits > $(X).planes
	cat $(X).input $(X).raw | $(V) U | cmp - $(X).planes
	cat $(X).input $(X).raw | $(V) T > $(X).returned
	$(C) transform < $(X) | cmp - $(X).returned
	$(C) invert < $(X).returned | cmp - $(X)
	shasum -a 256 $(X).input $(X).frame $(X).raw $(X).returned

check: prepare
	$(MAKE) --no-print-directory batch ID=basis
	$(foreach i,$(SEQ),$(MAKE) --no-print-directory batch ID=bin-$(i) && ) true
	cat $(foreach i,$(SEQ),$(B)/bin-$(i).returned) > $(B)/all.tsv
	cat $(A)/labels.tsv $(A)/taper.tsv $(B)/all.tsv > $(B)/grade.in
	$(Z) J < $(B)/grade.in > $(B)/jumps.tsv
	$(Z) C < $(B)/grade.in > $(B)/scores.tsv
	cmp $(B)/jumps.tsv evidence/jumps.tsv
	cmp $(B)/scores.tsv evidence/scores.tsv
	shasum -a 256 $(B)/all.tsv $(B)/jumps.tsv $(B)/scores.tsv
	@sed -n '1p;129p;257p' $(B)/scores.tsv
	$(MAKE) --no-print-directory negative
	@echo "PASS offline basis, all 29 batches, original sum and 127 controls"

check-linux:
	$(MAKE) --no-print-directory check V=$(B)/tcLive
	env -i $(B)/tcLive L < $(B)/basis.input >/dev/null; test $$? = 77
	@echo "PASS unarmed client refused before queue access"

negative:
	cat $(B)/mutant $(B)/basis | $(V) D > /dev/null; test $$? = 90
	head -c 1791 $(B)/basis.input | $(V) D > /dev/null; test $$? = 65
	$(B)/tcPacket < /dev/null; test $$? = 65
	dd if=/dev/zero bs=208896 count=1 2>/dev/null | $(B)/tcPacket; test $$? = 90
	sed '1s/^1.7.3/1	7	16777216/' $(B)/basis > $(B)/wide
	cat $(B)/code $(B)/wide | $(V) D >/dev/null; test $$? = 65
	cat $(B)/bin-ab.input $(B)/bin-aa.raw | $(V) T >/dev/null; test $$? = 94
	cp $(B)/basis.raw $(B)/changed
	printf '\001' | dd of=$(B)/changed bs=1 seek=0 conv=notrunc 2>/dev/null
	cat $(B)/basis.input $(B)/changed | $(V) T >/dev/null; test $$? = 94
	sed '2s/^[0-9]*/14134725142/' $(A)/search.tsv | $(Z) B > /dev/null; test $$? = 87
	sed '1s/^[0-9]*/3/' $(B)/grade.in | $(Z) C > /dev/null; test $$? = 67
	sed '8191s/^1.7.[^[:space:]]*/1	7	1/' $(B)/grade.in | $(Z) J >/dev/null; test $$? = 90
	sed '$$s/0$$/1/' $(B)/grade.in | $(Z) C >/dev/null; test $$? = 92
	@echo "PASS changed instruction, frame, bounds, stale and damaged returns, height, ordering, sum and padding controls"

proof: | $(B)
	! grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$$)' proofs/*.lean
	cd proofs && $(LEAN) TensorCheck.lean > ../$(B)/TensorCheck.txt
	cmp $(B)/TensorCheck.txt evidence/TensorCheck.txt
	cd proofs && { $(LEAN) BrokenTensor.lean > ../$(B)/BrokenTensor.raw 2>&1; test $$? = 1; }
	test "$$(grep -c 'is false' $(B)/BrokenTensor.raw)" = 2
	printf '%s\n' 'The nine positive statements and their axiom reports are in TensorCheck.txt' \
	    'sorry_count=0' 'native_decide_count=0' 'axioms=[propext, Classical.choice, Quot.sound]' \
	    'negative control rejected (BrokenTensor.lean, exit 1)' 'Raw negative diagnostic' > $(B)/BrokenTensor.txt
	cat $(B)/BrokenTensor.raw >> $(B)/BrokenTensor.txt
	cmp $(B)/BrokenTensor.txt evidence/BrokenTensor.txt
	@echo "PASS nine axiom reports and two deliberately false statements"

certify: | $(B)
	@dir=$$(mktemp -d $(B)/digits.XXXXXXXX) && $(MAKE) --no-print-directory digit-data CERT="$$dir"

digit-data:
	test -n "$(CERT)"
	cat $(EV)/specs/native/induction.evp $(EV)/specs/native/arithmetic.evp proofs/Digit.evp > $(CERT)/all.evp
	env -i PATH=/usr/bin:/bin $(EV_BIN)/evidentia_store author $(CERT)/all.evp $(CERT)/all.omev2
	cmp $(CERT)/all.omev2 proofs/Digit.omev2
	env -i PATH=/usr/bin:/bin $(EV_BIN)/evidentia_kernel_v2 --verify-v2 $(CERT)/all.omev2 --no-axioms --require-root $(DIGIT_ROOT)
	cat $(CERT)/all.evp proofs/Lost.evp > $(CERT)/bad.evp
	env -i PATH=/usr/bin:/bin $(EV_BIN)/evidentia_store author $(CERT)/bad.evp $(CERT)/bad.omev2
	env -i PATH=/usr/bin:/bin $(EV_BIN)/evidentia_kernel_v2 --verify-v2 $(CERT)/bad.omev2 --no-axioms; test $$? = 76
	@echo 'PASS three-digit additive identity and rejection of the dropped high digit'
