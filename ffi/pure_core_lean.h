#ifndef OPENDP_PURE_CORE_LEAN_H
#define OPENDP_PURE_CORE_LEAN_H

#include <lean/lean.h>

/* Checked against emitted Lean C by scripts/build-native.sh. */
lean_obj_res odp_pure_lean_open(uint64_t, uint64_t, lean_obj_arg, lean_obj_arg);
lean_obj_res odp_pure_lean_submit(lean_obj_arg, uint64_t, uint8_t);
lean_obj_res odp_pure_lean_report(lean_obj_arg, uint64_t);
uint8_t odp_pure_lean_tag(lean_obj_arg);
lean_obj_res odp_pure_lean_child(lean_obj_arg);
lean_obj_res odp_pure_lean_text(lean_obj_arg);

#endif
