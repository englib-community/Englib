/* Linker script of the checker on Linux (scripts/build_checker.py; lld): an addition to the
   linker's own layout, not a replacement. Every start runs one short initialiser per module, about
   a thousand of them, spread over all the code, and each sets a few variables spread over all the
   data: this loads a large part of the program into memory. Here they lie side by side, apart from
   the values that Lean computes on first use (`___closed__`), which no start needs. It changes
   where things lie in the file, not what they do. The order of the sections of one kind matters:
   a function goes to the first pattern that takes it. */
SECTIONS { .text.closed : { *(.text._init_*___closed__*) } } INSERT BEFORE .text;
SECTIONS { .text.modinit : { *(.text.runtime_initialize_*) *(.text._init_*) } } INSERT BEFORE .text;
SECTIONS { .bss.closed : { *(.bss.*___closed__*) } } INSERT BEFORE .bss;
SECTIONS
{
  .bss.modinit : { *(.bss._G_runtime_initialized) *(.bss.l_*) *(.bss.lp_*) }
} INSERT BEFORE .bss;
