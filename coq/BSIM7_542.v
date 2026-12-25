(* BSIM7_542.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 542) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113188060315 ops=30399635 p=12 *)
Lemma bsim_542_00 : halts (TM_from_str "1RB1LB_0LC0RD_1LA1RC_1RE1RB_1LF0RC_0LG0LE_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30399651). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=75308017167 ops=30593389 p=12 *)
Lemma bsim_542_01 : halts (TM_from_str "1RB1LE_0RC0RG_1RD1RB_0LA1LD_1RF0RD_0LD1RE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30593405). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=76162093702 ops=30838942 p=12 *)
Lemma bsim_542_02 : halts (TM_from_str "1RB1LG_1LC1RA_---0LD_1RD1RE_1LC0RF_0RB1LG_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30838958). vm_cast_no_check (eq_refl (Some true)). Qed.
