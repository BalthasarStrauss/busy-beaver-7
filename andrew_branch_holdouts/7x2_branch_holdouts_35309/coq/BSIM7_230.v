(* BSIM7_230.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 230) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11153009469 ops=491091 p=12 *)
Lemma bsim_230_00 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0LE_0LA1LD_---0RA_1LD1LG_0LC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 491107). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11153009471 ops=491092 p=12 *)
Lemma bsim_230_01 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0LE_0LA1LD_---0RA_1LD1LG_0LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 491108). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11153009471 ops=491092 p=12 *)
Lemma bsim_230_02 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0LE_0LA1LD_---0RA_1LD1LG_0LC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 491108). vm_cast_no_check (eq_refl (Some true)). Qed.
