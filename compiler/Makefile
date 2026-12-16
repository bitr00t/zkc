# Builds with plain GHC — the compiler depends only on boot libraries
# (base, containers, mtl), so there is no package manager in the loop.
#
# Runs on Linux, macOS and Windows. Everything here stays within GNU Make 3.81,
# because that is what macOS and the winget package GnuWin32.Make ship.
GHC ?= ghc
BUILD := build
SRC := src
TESTS := tests

# Windows: GHC appends .exe to its output, so the targets have to carry the
# suffix too, or make never sees them as up to date.
#
# The recipes run in cmd.exe or in a POSIX sh, depending on whether make finds
# an sh.exe on PATH (it does inside Git Bash). Probe for it instead of guessing
# from the OS: cmd.exe echoes the quotes back, sh strips them.
ifeq ($(OS),Windows_NT)
  EXE := .exe
  ifeq ($(shell echo "probe"),"probe")
    CMD_SHELL := 1
  endif
endif

ifdef CMD_SHELL
  MKDIR_BUILD = if not exist $(BUILD) mkdir $(BUILD)
  CLEAN_BUILD = if exist $(BUILD) rmdir /S /Q $(BUILD)
  RUN_SPEC = $(BUILD)\spec$(EXE)
else
  MKDIR_BUILD = mkdir -p $(BUILD)
  CLEAN_BUILD = rm -rf $(BUILD)
  RUN_SPEC = ./$(BUILD)/spec$(EXE)
endif

ZKC := $(BUILD)/zkc$(EXE)
SPEC := $(BUILD)/spec$(EXE)

# All .hs files below a directory. Pure make rather than $(shell find ...):
# on Windows, `find` is an unrelated text search tool.
hs_files = $(foreach f,$(wildcard $(1)/*),$(call hs_files,$(f)) $(filter %.hs,$(f)))
SRC_FILES := $(call hs_files,$(SRC))
TEST_FILES := $(call hs_files,$(TESTS))

.PHONY: all test clean

all: $(ZKC)

$(ZKC): $(SRC_FILES)
	@$(MKDIR_BUILD)
	$(GHC) -O1 -Wall -Wno-unused-imports -Wno-name-shadowing -i$(SRC) -outputdir $(BUILD)/objs -o $@ $(SRC)/Main.hs

$(SPEC): $(SRC_FILES) $(TEST_FILES)
	@$(MKDIR_BUILD)
	$(GHC) -O0 -i$(SRC) -i$(TESTS) -outputdir $(BUILD)/test-objs -o $@ $(TESTS)/Spec.hs

test: $(SPEC)
	$(RUN_SPEC)

clean:
	$(CLEAN_BUILD)
