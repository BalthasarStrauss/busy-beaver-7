(* BSIM7_053.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 53) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=174009529062 ops=50162993 p=12 *)
Lemma bsim_053_00 : halts (TM_from_str "1RB0LG_1LC1RA_---0RD_1RC0LE_1LF0LB_1RE1LF_1LD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 50163009). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=77735518466205 ops=50214312 p=12 *)
Lemma bsim_053_01 : halts (TM_from_str "1RB0LD_0LC0RF_1LA1RC_0RE0LF_1LB---_1LA0RG_1RC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 50214328). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=96511733629448 ops=50220653 p=12 *)
Lemma bsim_053_02 : halts (TM_from_str "1RB1RC_1LC0LD_0RF1LD_0LE0LB_1RC0LD_0RG1LD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 50220669). vm_cast_no_check (eq_refl (Some true)). Qed.
