(* BSIM7_076.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 76) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70450589537666 ops=71384496 p=12 *)
Lemma bsim_076_00 : halts (TM_from_str "1RB0LC_1LC0RD_1LA1LD_1RE1LF_1LB0RA_0LA1LG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71384512). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36151287744733 ops=72992779 p=12 *)
Lemma bsim_076_01 : halts (TM_from_str "1RB---_0RC1RC_1RD1RA_1LE0RC_1LF0LE_0LG0LD_1LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 72992795). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=947877537681527 ops=73266480 p=12 *)
Lemma bsim_076_02 : halts (TM_from_str "1RB0LD_1RC0RB_1LA1LC_1LG0LE_0LF---_0LD0LG_1LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 73266496). vm_cast_no_check (eq_refl (Some true)). Qed.
