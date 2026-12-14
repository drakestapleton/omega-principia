# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Offline edition of the original check target for the assembled source.
# OUT is an absolute scratch path chosen by the caller. Keep the fixtures there.
TARGET ?= a64linux
OUT ?= $(CURDIR)/build
ifeq ($(TARGET),a64macos)
OMC ?= $(HOME)/.local/bin/omc
HASH := shasum -a 256
else ifeq ($(TARGET),a64linux)
OMC ?= $(HOME)/.local/bin/omc
HASH := sha256sum
else
$(error TARGET must be a64linux or a64macos)
endif
APP := $(OUT)/wSearch
FX := $(OUT)/wSynthetic
.PHONY: check
.DELETE_ON_ERROR:
.DEFAULT_GOAL := check
$(OUT):
	mkdir -p "$@"

$(OUT)/%: ../../../assembled/%.om $(OMC) | $(OUT)
ifeq ($(TARGET),a64macos)
	@{ printf 'target a64macos\n'; cat "$<"; } | "$(OMC)" >"$@"
	@chmod 700 "$@"
	@codesign --force --sign - --identifier "io.interplane.omega.$(@F)" "$@"
else
	@"$(OMC)" <"$<" >"$@"
	@chmod 700 "$@"
endif

# Every run owns a new scratch directory. Keep failure artifacts for inspection.
check: $(APP) $(FX)
	@set -eu; umask 077; d=$$(mktemp -d "$(OUT)/check.XXXXXXXX"); \
	app="$(APP)"; fx="$(FX)"; printf 'Scratch %s\n' "$$d"; \
	for mode in 1 2 3 4 5 6 7 8 9; do "$$fx" "$$mode" >"$$d/$$mode"; done; \
	"$$app" map "$$d/1" >"$$d/map"; \
	cut -f1-6 "$$d/map" | cmp - map.expect; \
	for mode in 3 4 5 6 7 8 9; do \
	  case "$$mode" in 7) want=69;; 9) want=67;; *) want=68;; esac; \
	  rc=0; "$$app" map "$$d/$$mode" >"$$d/bad" || rc=$$?; \
	  test "$$rc" = "$$want"; test ! -s "$$d/bad"; \
	done; \
	"$$app" compare "$$d/1" "$$d/2" >"$$d/diff"; cmp "$$d/diff" compare.expect; \
	"$$fx" 10 >"$$d/tiktoken.model"; \
	printf 'a\n a\nb\nc\n' >"$$d/terms"; printf '0\n1\n2\n3\n' >"$$d/ids"; \
	"$$app" words "$$d" <"$$d/terms" | cmp - "$$d/ids"; \
	rc=0; printf 'a\nunknown\n' | "$$app" words "$$d" >"$$d/bad" 2>/dev/null || rc=$$?; \
	test "$$rc" = 78; test ! -s "$$d/bad"; \
	"$$fx" 12 >"$$d/model.safetensors.index.json"; \
	rc=0; "$$app" catalog "$$d" >"$$d/bad" || rc=$$?; test "$$rc" = 74; test ! -s "$$d/bad"; \
	"$$fx" 0 >"$$d/model.safetensors.index.json"; \
	for mode in 11 31 32 33; do "$$fx" "$$mode" >"$$d/model-000$$mode-of-00033.safetensors"; done; \
	"$$app" catalog "$$d" >"$$d/table"; test "$$(wc -l <"$$d/table")" -eq 17; \
	rc=0; printf '1 1\n' | "$$app" routes "$$d" >"$$d/bad" || rc=$$?; test "$$rc" = 64; test ! -s "$$d/bad"; \
	rc=0; printf '248320\n' | "$$app" routes "$$d" >"$$d/bad" || rc=$$?; test "$$rc" = 64; test ! -s "$$d/bad"; \
	"$$app" explain "$$d" "$$d/cache" <"$$d/terms" >"$$d/explain" 2>"$$d/fresh"; \
	cut -f1-13 "$$d/explain" | cmp - explain.expect; \
	"$$app" explain "$$d" "$$d/cache" <"$$d/terms" >"$$d/again" 2>"$$d/hit"; \
	cmp "$$d/explain" "$$d/again"; grep -Fq 'reused_sign_rows=1024  rescanned_sign_rows=0' "$$d/hit"; \
	"$$app" digest "$$d" "$$d/cache" <"$$d/terms" >"$$d/digest" 2>"$$d/digest-status"; \
	(cd "$$d" && $(HASH) -c -) <fixture.sha256; \
	"$$app" raw "$$d" "$$d/cache" <"$$d/ids" >"$$d/raw" 2>/dev/null; test "$$(wc -c <"$$d/raw")" -eq 73760; \
	"$$app" routes "$$d" <"$$d/ids" >"$$d/routes" 2>/dev/null; test "$$(wc -l <"$$d/routes")" -eq 33; \
	"$$app" cortex "$$d" "$$d/cache" <"$$d/ids" >"$$d/verified" 2>/dev/null; \
	"$$app" delta "$$d/verified" <"$$d/digest" >"$$d/change"; test "$$(wc -l <"$$d/change")" -eq 8; \
	"$$app" delta "$$d/digest" <"$$d/digest" >"$$d/none"; test ! -s "$$d/none"; \
	sed 's/Normalized mass/Changed mass/' "$$d/digest" >"$$d/conflict"; \
	rc=0; "$$app" delta "$$d/verified" <"$$d/conflict" >"$$d/bad" || rc=$$?; test "$$rc" = 77; test ! -s "$$d/bad"; \
	"$$app" book "$$d" "$$d/new.cx" "$$d/cache" <"$$d/terms" >"$$d/book" 2>/dev/null; \
	grep -Fq 'Tensors=16 observations=17 claims=53' "$$d/book"; \
	test "$$(head -c 8 "$$d/new.cx")" = CXLOG001; cp "$$d/new.cx" "$$d/copy"; \
	rc=0; "$$app" directory "$$d" "$$d/new.cx" >"$$d/bad" || rc=$$?; test "$$rc" = 80; cmp "$$d/copy" "$$d/new.cx"; \
	"$$fx" 34 >"$$d/model-00033-of-00033.safetensors"; \
	"$$app" signs "$$d" "$$d/cache" <"$$d/ids" >"$$d/revised" 2>"$$d/row"; \
	grep -Fq 'revised_router_rows=1' "$$d/row"; \
	"$$app" signs "$$d" <"$$d/ids" >"$$d/direct" 2>/dev/null; cmp "$$d/revised" "$$d/direct"; \
	"$$app" explain "$$d" "$$d/cache" <"$$d/terms" >"$$d/moved" 2>/dev/null; \
	test "$$(sed -n '2p' "$$d/moved" | cut -f5)" = 2; \
	"$$fx" 35 >"$$d/model-00033-of-00033.safetensors"; \
	rc=0; "$$app" signs "$$d" "$$d/cache" <"$$d/ids" >"$$d/bad" 2>/dev/null || rc=$$?; test "$$rc" = 75; test ! -s "$$d/bad"; \
	"$$fx" 33 >"$$d/model-00033-of-00033.safetensors"; \
	printf 'a\n' >"$$d/root"; \
	rc=0; "$$app" auto "$$d" >"$$d/bad" 2>/dev/null || rc=$$?; test "$$rc" = 75; test ! -s "$$d/bad"; \
	"$$fx" 36 >"$$d/model-00032-of-00033.safetensors"; \
	"$$app" peaks "$$d" >"$$d/peaks"; cut -f1,4,5,9 "$$d/peaks" | cmp - peaks.expect; \
	"$$app" neighbors "$$d" <"$$d/root" >"$$d/near"; \
	"$$app" auto "$$d" >"$$d/auto" 2>/dev/null; \
	"$$app" auto "$$d" "$$d/auto.cx" >"$$d/auto.log" 2>/dev/null; \
	grep -Fq 'Tensors=16 observations=24 claims=72' "$$d/auto.log"; \
	"$$app" discover "$$d" <"$$d/root" >"$$d/discover" 2>/dev/null; \
	"$$app" delta "$$d/auto" <"$$d/auto" >"$$d/none"; test ! -s "$$d/none"; \
	"$$fx" 38 >"$$d/tiktoken.model"; "$$app" peaks "$$d" >"$$d/unicode"; \
	(cd "$$d" && $(HASH) -c -) <discovery.sha256; \
	for i in 39 40; do \
	  "$$fx" "$$i" >"$$d/tiktoken.model"; \
	  rc=0; "$$app" neighbors "$$d" <"$$d/root" >"$$d/bad" || rc=$$?; \
	  test "$$rc" = 78; test ! -s "$$d/bad"; \
	done; \
	"$$fx" 10 >"$$d/tiktoken.model"; "$$fx" 37 >"$$d/model-00032-of-00033.safetensors"; \
	for op in neighbors peaks; do \
	  rc=0; "$$app" "$$op" "$$d" <"$$d/root" >"$$d/bad" || rc=$$?; \
	  test "$$rc" = 75; test ! -s "$$d/bad"; \
	done; \
	printf 'WEIGHT-INTAKE PASS synthetic fixtures, exact replay, sign change, discovery, offline logs and negative controls\n'
