(* BSIM7_298.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 298) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=65457330662 ops=1228763 p=12 *)
Lemma bsim_298_00 : ~ halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF0RG_1RF0RA_0RD---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 1228779). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=65457330658 ops=1228763 p=12 *)
Lemma bsim_298_01 : ~ halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF0RG_1RF0RA_0RE---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 1228779). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=65457330662 ops=1228763 p=12 *)
Lemma bsim_298_02 : ~ halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF0RG_1RF0RA_1LB---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 1228779). vm_cast_no_check (eq_refl (Some false)). Qed.
