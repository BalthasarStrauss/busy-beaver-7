(* BSIM7_062.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 62) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12530407697 ops=331789 p=10 *)
Lemma bsim_062_00 : halts (TM_from_str "1RB0LA_0RC0RC_1LC1RD_1RE1LA_1RC1RF_0RG0RE_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 331805). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20707746957 ops=334687 p=12 *)
Lemma bsim_062_01 : halts (TM_from_str "1RB---_1RC0LC_1LD1RF_1LG0LE_0LA0RA_1LB0RF_1LF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 334703). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10354620441 ops=334687 p=12 *)
Lemma bsim_062_02 : halts (TM_from_str "1RB---_1RC0LC_1LD1RG_1LF0LE_0LA1LD_1LG1RC_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 334703). vm_cast_no_check (eq_refl (Some true)). Qed.
