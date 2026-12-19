import Lake
open Lake DSL

package «lu_plp» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «LuPLP» where
  srcDir := "."
