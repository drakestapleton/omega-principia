# Host build, invocation, comparison and digest collection only.
.NOTPARALLEL:
B := build
R := $(B)/replay
C := $(B)/characters
O := $(B)/observations
MAC_OMC ?= $(HOME)/.local/bin/omc
OMC ?= ./omc
PIN := 34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3
EV ?= $(HOME)/workspace/omega-evidentia
ifeq ($(shell uname -s),Darwin)
EV_BIN ?= $(EV)/build/macos
else
EV_BIN ?= $(EV)/build
endif
EV_ROOT := 8497412dbc4f42c11d9c4f7471221a625e0c9d3be6e8b34f6941d028f69cdf21

.PHONY: help mac linux inspect check negative certify proofs audit
help:
	@echo 'make mac or make linux OMC=/path/to/pin, then make check'
	@echo 'make wave-mac or wave-linux, then wave-check and optionally compare-both'
	@echo 'make proofs for native certificates, make native for the complete Omega replay (see om34/README.md)'
	@echo 'make -C resolution/steps/bands check for the two-band comparison from saved observations'
	@echo 'make -C resolution check for the chart and evidence, or make -C resolution replay for the new search and forecasts'

$(B):
	mkdir -p $(B)

mac: | $(B)
	@echo 'target a64macos'
	@shasum -a 256 < "$(MAC_OMC)"
	@shasum -a 256 characters.om observations.om
	{ printf 'target a64macos\n'; cat characters.om; } > $(C).mac.om
	{ printf 'target a64macos\n'; cat observations.om; } > $(O).mac.om
	"$(MAC_OMC)" < $(C).mac.om > $(C).new
	"$(MAC_OMC)" < $(O).mac.om > $(O).new
	chmod 700 $(C).new $(O).new
	codesign --force -s - $(C).new
	codesign --force -s - $(O).new
	mv $(C).new $(C)
	mv $(O).new $(O)
	codesign --verify --strict $(C)
	codesign --verify --strict $(O)
	@shasum -a 256 $(C).mac.om $(O).mac.om $(C) $(O)

linux: | $(B)
	@echo 'target Linux ARM64, omega-mv 6c562dd1f7ab01fd9a2638e74a7330ec4c941ad8'
	@sha256sum < "$(OMC)"
	@test "$$(sha256sum < "$(OMC)" | cut -d' ' -f1)" = "$(PIN)"
	@sha256sum characters.om observations.om
	"$(OMC)" < characters.om > $(C).new
	"$(OMC)" < observations.om > $(O).new
	chmod 700 $(C).new $(O).new
	mv $(C).new $(C)
	mv $(O).new $(O)
	@sha256sum $(C) $(O)

inspect:
	@echo 'characters.om'
	omega-inspector scan characters.om --strict --json
	@echo 'observations.om'
	omega-inspector scan observations.om --strict --json
	@echo 'waves.om'
	omega-inspector scan waves.om --strict --json

check: | $(B)
	mkdir -p $(R)
	printf A | $(O) > $(R)/seven
	cmp $(R)/seven examples/seven.tsv
	printf F | $(O) > $(R)/factors
	cmp $(R)/factors evidence/factors.tsv
	printf S | $(O) > $(R)/scales
	cmp $(R)/scales evidence/scales.tsv
	printf L | $(O) > $(R)/weights
	cmp $(R)/weights evidence/weights.tsv
	printf D | $(O) > $(R)/differences
	cmp $(R)/differences evidence/differences.tsv
	printf P | $(O) > $(R)/shapes
	cmp $(R)/shapes evidence/shapes.tsv
	printf Z | $(O) > $(R)/heat
	cmp $(R)/heat evidence/heat.tsv
	printf W | $(O) > $(R)/weighted
	cmp $(R)/weighted examples/weighted.tsv
	$(C) transform < $(R)/weighted > $(R)/wm
	cmp $(R)/wm evidence/weighted-modes.tsv
	$(C) invert < $(R)/wm > $(R)/wi
	cmp $(R)/wi examples/weighted.tsv
	$(C) even < $(R)/weighted > $(R)/we
	$(C) predict < $(R)/we > $(R)/wp
	paste $(R)/weighted $(R)/wp > $(R)/wj
	$(C) grade < $(R)/wj > $(R)/wg
	cmp $(R)/wg evidence/weighted-errors.tsv
	@echo 'PASS arithmetic and dimensionless blackbody data'
	$(C) transform < $(R)/seven > $(R)/modes
	cmp $(R)/modes evidence/modes.tsv
	$(C) invert < $(R)/modes > $(R)/original
	cmp $(R)/original examples/seven.tsv
	$(C) even < $(R)/seven > $(R)/even
	cmp $(R)/even evidence/even.tsv
	$(C) predict < $(R)/even > $(R)/forecasts
	cmp $(R)/forecasts evidence/forecasts.tsv
	$(C) radial < $(R)/even > $(R)/distance
	cmp $(R)/forecasts $(R)/distance
	paste $(R)/seven $(R)/forecasts > $(R)/pairs
	$(C) grade < $(R)/pairs > $(R)/errors
	cmp $(R)/errors evidence/errors.tsv
	$(C) energy < $(R)/seven > $(R)/energy
	cmp $(R)/energy evidence/energy.tsv
	$(C) flip < $(R)/seven > $(R)/rev
	$(C) odd < $(R)/rev > $(R)/flipped
	cmp $(R)/even $(R)/flipped
	$(C) flip < $(R)/rev > $(R)/twice
	cmp $(R)/twice $(R)/seven
	$(C) probes < $(R)/seven > $(R)/probes
	cmp $(R)/probes evidence/probes.tsv
	$(C) infer < $(R)/probes > $(R)/infer
	cmp $(R)/infer evidence/infer.tsv
	$(C) verify < $(R)/seven > $(R)/verify
	cmp $(R)/verify evidence/check-seven.tsv
	$(C) probes < examples/three.tsv > $(R)/small
	cmp $(R)/small evidence/probe-three.tsv
	$(C) infer < $(R)/small > $(R)/small-infer
	cmp $(R)/small-infer evidence/infer-three.tsv
	$(C) verify < examples/three.tsv > $(R)/small-check
	cmp $(R)/small-check evidence/check-three.tsv
	@echo 'PASS inversion, parity forecasts, squared errors and blind cases'
	printf T | $(O) > $(R)/trials
	printf E | $(O) > $(R)/expected
	$(C) probes < $(R)/trials > $(R)/partial
	$(C) infer < $(R)/partial > $(R)/recovered
	cmp $(R)/expected $(R)/recovered
	$(C) verify < $(R)/trials > $(R)/all-modes
	cmp $(R)/all-modes evidence/all-modes.tsv
	$(C) odd < $(R)/trials > $(R)/odd
	cut -f1-2,6- $(R)/recovered > $(R)/just-values
	cmp $(R)/odd $(R)/just-values
	@echo 'PASS 128 cases with common even observations, both signs of every high mask'
	$(C) count < examples/weights.tsv > $(R)/count
	cmp $(R)/count evidence/count.tsv
	$(C) bands < examples/gaps.tsv > $(R)/bands
	cmp $(R)/bands evidence/bands.tsv
	printf M | $(O) > $(R)/max
	$(C) count < $(R)/max > $(R)/max-count
	cmp $(R)/max-count evidence/max-count.tsv
	printf B | $(O) > $(R)/stress
	$(C) energy < $(R)/stress > $(R)/stress-energy
	cmp $(R)/stress-energy evidence/stress.tsv
	$(C) transform < $(R)/stress > $(R)/stress-modes
	$(C) invert < $(R)/stress-modes > $(R)/roundtrip
	cmp $(R)/roundtrip $(R)/stress
	$(C) even < $(R)/stress > $(R)/endpoints
	$(C) predict < $(R)/endpoints > $(R)/end-p
	$(C) radial < $(R)/endpoints > $(R)/end-r
	cmp $(R)/end-p $(R)/end-r
	paste $(R)/stress $(R)/end-p > $(R)/end-j
	$(C) grade < $(R)/end-j > $(R)/end-g
	@echo 'PASS exact concentration, signed thresholds and boundary sizes'
	$(MAKE) negative
	@echo 'PASS native replay'

negative:
	mkdir -p $(R)
	printf '?' | $(O) > /dev/null; test $$? = 64
	printf 'AA' | $(O) > /dev/null; test $$? = 64
	printf X | $(O) > $(R)/missing; test $$? = 81
	cmp $(R)/missing evidence/missing-two.tsv
	$(C) unknown < /dev/null; test $$? = 64
	$(C) transform < /dev/null; test $$? = 65
	printf '1 1 1 2' | $(C) transform; test $$? = 65
	printf '1 1 1  2\n' | $(C) transform; test $$? = 65
	printf '1 1 0 2\n1 1 0 2\n' | $(C) transform > /dev/null; test $$? = 65
	printf '1 1 1 2 3\n' | $(C) transform; test $$? = 65
	printf '1 1 100000000001 0\n' | $(C) transform; test $$? = 65
	printf '1 1 -100000000001 0\n' | $(C) transform; test $$? = 65
	printf '1 0 2\n' | $(C) transform; test $$? = 65
	printf '1 10 2\n' | $(C) transform; test $$? = 65
	printf '1 2 0 0 0 0\n' | $(C) even; test $$? = 65
	printf '1 1 1 0\n' | $(C) invert; test $$? = 66
	printf '1 1 200000000000 200000000000\n' | $(C) invert; test $$? = 66
	printf '1 1 3 6 2 1 1 3\n' | $(C) grade >/dev/null; test $$? = 67
	printf '1 1 3 6 1 1 2 3\n' | $(C) grade >/dev/null; test $$? = 67
	printf '1 1 3 6 1 1 1 7\n' | $(C) grade >/dev/null; test $$? = 68
	printf '1 1 0 0\n' | $(C) count; test $$? = 69
	printf '1 1 1 -1\n' | $(C) count; test $$? = 65
	printf '1 1 1 250001\n' | $(C) count; test $$? = 65
	printf '1 3 1 1 1 1 1 1\n' | $(C) infer; test $$? = 65
	printf '1 3 -100000000000 0 0 0 100000000000 100000000000 100000000000\n' | $(C) infer > $(R)/too-big
	printf '1\t3\t3\t7\t-600000000000\n' | cmp - $(R)/too-big
	@echo 'PASS controls including omitted prime 2, zero mass, corrupted forecast and out-of-range completion'

certify: | $(B)
	@dir=$$(mktemp -d $(B)/certificate.XXXXXXXX) && $(MAKE) --no-print-directory certificate CERT="$$dir"

# The store creates a new object exclusively. Preserve earlier runs.
.PHONY: certificate
certificate:
	test -n "$(CERT)"
	cat $(EV)/specs/native/induction.evp $(EV)/specs/native/arithmetic.evp proofs/Butterfly.evp > $(CERT)/all.evp
	env -i PATH=/usr/bin:/bin $(EV_BIN)/evidentia_store author $(CERT)/all.evp $(CERT)/all.omev2
	cmp $(CERT)/all.omev2 proofs/Butterfly.omev2
	env -i PATH=/usr/bin:/bin $(EV_BIN)/evidentia_kernel_v2 --verify-v2 $(CERT)/all.omev2 --no-axioms --require-root $(EV_ROOT)
	cat $(CERT)/all.evp proofs/Wrong.evp > $(CERT)/bad.evp
	env -i PATH=/usr/bin:/bin $(EV_BIN)/evidentia_store author $(CERT)/bad.evp $(CERT)/bad.omev2
	env -i PATH=/usr/bin:/bin $(EV_BIN)/evidentia_kernel_v2 --verify-v2 $(CERT)/bad.omev2 --no-axioms; test $$? = 76
	@echo 'PASS native certificate plus deliberately false equation'

# Every active certificate is rebuilt from native declarations.
proofs: certify cut-certificate
	$(MAKE) -C sm121 certify
	$(MAKE) -C sm121/thermal certify
	$(MAKE) -C om34 certify
	$(MAKE) -C om34/five certify

audit: check proofs

# The height search uses bounded chunks. The reference is optional and
# only the separate compare-table target reads it.
W := $(B)/waves
H := $(B)/waves-data
LIMIT ?=
CHUNKS := 00 01 02 03 04 05 06 07 08 09 10 11 12 13 14
PARTS := $(addprefix $(H)/part.,$(CHUNKS))
.PHONY: wave-mac wave-linux heights compare-table wave-check wave-negative wave-audit

wave-mac: | $(B)
	@echo 'target a64macos'
	@shasum -a 256 < "$(MAC_OMC)"
	@shasum -a 256 waves.om
	{ printf 'target a64macos\n'; cat waves.om; } > $(W).mac.om
	"$(MAC_OMC)" < $(W).mac.om > $(W).new
	chmod 700 $(W).new
	codesign --force -s - $(W).new
	mv $(W).new $(W)
	codesign --verify --strict $(W)
	@shasum -a 256 $(W).mac.om $(W)

wave-linux: | $(B)
	@echo 'target Linux ARM64, omega-mv 6c562dd1f7ab01fd9a2638e74a7330ec4c941ad8'
	@sha256sum < "$(OMC)"
	@test "$$(sha256sum < "$(OMC)" | cut -d' ' -f1)" = "$(PIN)"
	@sha256sum waves.om
	"$(OMC)" < waves.om > $(W).new
	chmod 700 $(W).new
	mv $(W).new $(W)
	@sha256sum $(W)

$(H):
	mkdir -p $(H)

$(H)/part.%: $(W) | $(H)
	printf '%s\n' '$*' | $(LIMIT) $(W) Z > $@.new
	mv $@.new $@

$(H)/search.tsv: $(PARTS)
	cat $(PARTS) > $@.new
	mv $@.new $@

$(H)/heights: $(H)/search.tsv
	$(LIMIT) $(W) B < $< > $@.new
	mv $@.new $@

heights: $(H)/heights
	@wc -l $(H)/search.tsv $(H)/heights
	@shasum -a 256 $(H)/search.tsv $(H)/heights

compare-table: heights
	test -n "$(TABLE)"
	head -n 16384 "$(TABLE)" > $(H)/reference
	@shasum -a 256 $(H)/reference
	cat $(H)/heights $(H)/reference > $(H)/pair
	$(LIMIT) $(W) Y < $(H)/pair > $(H)/comparison.tsv
	@cat $(H)/comparison.tsv

$(H)/prefix.tsv: $(W) | $(H)
	$(LIMIT) $(W) H > $@.new
	mv $@.new $@

.PHONY: wave-run
wave-run: $(H)/prefix.tsv $(H)/heights
	head -n 512 $(H)/heights > $(H)/head
	cat $(H)/prefix.tsv $(H)/head > $(H)/head-test
	$(LIMIT) $(W) C < $(H)/head-test > $(H)/head-test.tsv
	printf '512\t512\t0\n' | cmp - $(H)/head-test.tsv
	@echo 'PASS direct search and series prefix'
	$(LIMIT) $(W) D < $(H)/prefix.tsv > $(H)/short.tsv
	cat $(H)/prefix.tsv $(H)/heights > $(H)/decode
	$(LIMIT) $(W) L < $(H)/decode > $(H)/sharp.tsv
	$(LIMIT) $(W) A < $(H)/decode > $(H)/taper.tsv
	@shasum -a 256 $(H)/short.tsv $(H)/sharp.tsv $(H)/taper.tsv
	$(W) U > $(H)/labels.tsv
	$(W) T > $(H)/truth
	head -n 511 $(H)/labels.tsv | cmp - $(H)/truth
	paste $(H)/short.tsv $(H)/truth > $(H)/short-input
	paste $(H)/sharp.tsv $(H)/labels.tsv > $(H)/sharp-input
	paste $(H)/taper.tsv $(H)/labels.tsv > $(H)/taper-input
	$(W) G < $(H)/short-input > $(H)/short-scores.tsv
	$(W) M < $(H)/short-input > $(H)/short-errors.tsv
	$(W) J < $(H)/sharp-input > $(H)/sharp-scores.tsv
	$(W) J < $(H)/taper-input > $(H)/taper-scores.tsv
	$(W) N < $(H)/sharp-input > $(H)/sharp-errors.tsv
	$(W) N < $(H)/taper-input > $(H)/taper-errors.tsv
	$(W) P < $(H)/sharp-input > $(H)/sharp-misses.tsv
	$(W) P < $(H)/taper-input > $(H)/taper-misses.tsv
	@tail -n 2 $(H)/taper-scores.tsv

WAVE_EVIDENCE := prefix search short sharp taper labels short-scores \
 short-errors sharp-scores sharp-errors sharp-misses taper-scores \
 taper-errors taper-misses

wave-check: wave-run
	$(foreach f,$(WAVE_EVIDENCE),cmp $(H)/$(f).tsv evidence/waves/$(f).tsv && ) echo 'PASS raw search, predictions, labels, errors and scores'
	$(MAKE) --no-print-directory wave-negative

wave-negative:
	$(W) '?' </dev/null; test $$? = 64
	printf '15\n' | $(W) Z; test $$? = 65
	printf '0' | $(W) Z; test $$? = 65
	printf '14134725142\t0\n' | $(W) B > /dev/null; test $$? = 84
	printf '14134725142\t100001\n' | $(W) B > /dev/null; test $$? = 65
	printf '14134725142\t0\n14134725142\t0\n' | $(W) B > /dev/null; test $$? = 87
	sed '1s/14134725142/14134725152/' $(H)/prefix.tsv > $(H)/bad-prefix
	cat $(H)/bad-prefix $(H)/head | $(W) C > $(H)/bad-head; test $$? = 85
	printf '512\t511\t10\n' | cmp - $(H)/bad-head
	cat $(H)/bad-prefix $(H)/heights | $(W) A > /dev/null; test $$? = 85
	cat $(H)/prefix.tsv $(H)/head | $(W) L > /dev/null; test $$? = 65
	cat $(H)/heights $(H)/heights | sed '1s/134725142/134725152/' | $(W) Y > $(H)/bad-pair; test $$? = 85
	printf '16384\t16383\t10\n' | cmp - $(H)/bad-pair
	sed '1s/693147181$$/693147182/' $(H)/short-input | $(W) G > /dev/null; test $$? = 86
	sed '1s/693147181$$/693147182/' $(H)/taper-input | $(W) J > /dev/null; test $$? = 86
	sed '2s/^3/4/' $(H)/sharp-input | $(W) N > /dev/null; test $$? = 65
	@echo 'PASS malformed chunks, residual cap, duplicate, truncated and changed heights, bad labels and misordered rows'

.PHONY: compare-platt
compare-platt: $(H)/heights
	test -n "$(PLATT)"
	@shasum -a 256 < "$(PLATT)"
	cat $(H)/heights "$(PLATT)" > $(H)/precise-pair
	$(W) V < $(H)/precise-pair > $(H)/platt.tsv
	cmp $(H)/platt.tsv evidence/waves/platt.tsv
	@cat $(H)/platt.tsv
	sed '1s/^1 /2 /' "$(PLATT)" > $(H)/bad-platt
	cat $(H)/heights $(H)/bad-platt | $(W) V > /dev/null; test $$? = 65
	sed '1s/134725142/134725152/' $(H)/precise-pair | $(W) V > /dev/null; test $$? = 85
	@echo 'PASS high-precision cross-check and damaged index and height controls'

.PHONY: compare-both
compare-both: compare-table compare-platt
	cmp $(H)/comparison.tsv evidence/waves/odlyzko.tsv
	cat $(H)/reference "$(PLATT)" | $(W) V > $(H)/cross.tsv
	cmp $(H)/cross.tsv evidence/waves/cross.tsv
	@cat $(H)/cross.tsv
	cat $(H)/prefix.tsv $(H)/reference > $(H)/second
	$(LIMIT) $(W) L < $(H)/second > $(H)/second-sharp
	$(LIMIT) $(W) A < $(H)/second > $(H)/second-taper
	@shasum -a 256 $(H)/second-sharp $(H)/second-taper
	paste $(H)/second-sharp evidence/waves/labels.tsv | $(W) N > $(H)/second-sharp-mask
	paste $(H)/second-taper evidence/waves/labels.tsv | $(W) N > $(H)/second-taper-mask
	cmp $(H)/second-sharp-mask evidence/waves/sharp-errors.tsv
	cmp $(H)/second-taper-mask evidence/waves/taper-errors.tsv
	@echo 'PASS second source, identical sharp and averaged decisions at all cutoffs'

wave-audit: wave-check cut-certificate

CUT_ROOT := 7333a0cac7f6af42615713ede676eddd39f5a035a0428ee2a3b2338f35955e20
.PHONY: cut-certificate cut-data
cut-certificate: | $(B)
	@dir=$$(mktemp -d $(B)/cut.XXXXXXXX) && $(MAKE) --no-print-directory cut-data CERT="$$dir"

cut-data:
	test -n "$(CERT)"
	cat $(EV)/specs/native/induction.evp proofs/Cut.evp > $(CERT)/all.evp
	env -i PATH=/usr/bin:/bin $(EV_BIN)/evidentia_store author $(CERT)/all.evp $(CERT)/cut.omev2
	cmp $(CERT)/cut.omev2 proofs/Cut.omev2
	env -i PATH=/usr/bin:/bin $(EV_BIN)/evidentia_kernel_v2 --verify-v2 $(CERT)/cut.omev2 --no-axioms --require-root $(CUT_ROOT)
	cat $(CERT)/all.evp proofs/BadCut.evp > $(CERT)/bad.evp
	env -i PATH=/usr/bin:/bin $(EV_BIN)/evidentia_store author $(CERT)/bad.evp $(CERT)/bad.omev2
	env -i PATH=/usr/bin:/bin $(EV_BIN)/evidentia_kernel_v2 --verify-v2 $(CERT)/bad.omev2 --no-axioms; test $$? = 76
	@echo 'PASS monotone cutoff certificate and deliberately reversed prediction'

# Native CPU replay. No target here submits a job to a device.
.PHONY: native native-base
native: native-base
	$(MAKE) -C resolution replay
	$(MAKE) -C resolution/steps replay
	$(MAKE) -C resolution/steps/bands replay
	$(MAKE) -C plaquettes replay

native-base:
ifeq ($(shell uname -s),Darwin)
	$(MAKE) mac wave-mac
	$(MAKE) check wave-check certify cut-certificate
	$(MAKE) -C sm121 mac check certify
	$(MAKE) -C sm121/thermal mac check certify
	$(MAKE) -C om34 mac check
else
	$(MAKE) linux wave-linux
	$(MAKE) check wave-check certify cut-certificate
	$(MAKE) -C sm121 linux check-linux certify
	$(MAKE) -C sm121/thermal linux check certify V=../build/tcLive
	$(MAKE) -C om34 linux check stages
endif
	$(MAKE) -C om34/five check
