CC      ?= gcc
RUSTC   ?= rustc
PYTHON  ?= python3
CFLAGS  ?= -O3 -std=c11 -march=native
RFLAGS  ?= -O --edition 2021 -C target-cpu=native

ifeq ($(OS),Windows_NT)
  EXT := .exe
  MKDIR_BIN := if not exist bin mkdir bin
  RM_BIN := if exist bin rmdir /s /q bin
else
  EXT :=
  MKDIR_BIN := mkdir -p bin
  RM_BIN := rm -rf bin
endif

C_BIN    := bin/ringlookup_tifs_c$(EXT)
RUST_BIN := bin/ringlookup_tifs_rs$(EXT)

.PHONY: all c rust verify bench fl clean

all: c rust

c: $(C_BIN)

$(C_BIN): core/ringlookup_tifs.c
	$(MKDIR_BIN)
	$(CC) $(CFLAGS) core/ringlookup_tifs.c -o $(C_BIN)

rust: $(RUST_BIN)

$(RUST_BIN): core/ringlookup_tifs.rs
	$(MKDIR_BIN)
	$(RUSTC) $(RFLAGS) core/ringlookup_tifs.rs -o $(RUST_BIN)

verify: all
	$(PYTHON) experiments/run_quick_verify.py

bench: all
	$(PYTHON) experiments/run_compiled_bench.py

fl:
	$(PYTHON) experiments/run_fl_collision.py

clean:
	$(RM_BIN)
