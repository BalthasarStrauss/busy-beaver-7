(* BSIM7_770.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 770) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92780953959426 ops=40281365 p=12 *)
Lemma bsim_770_00 : halts (TM_from_str "1RB1LG_0LC0RF_0LD1LB_1LE0LA_0LF1RF_1RD0RA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40281381). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=528316036030359 ops=40293886 p=12 *)
Lemma bsim_770_01 : halts (TM_from_str "1RB1LA_1LC0RF_0LD0LB_1LE0RF_1RF---_1LB1RG_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40293902). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=81235568233637 ops=40328036 p=12 *)
Lemma bsim_770_02 : halts (TM_from_str "1RB0RF_1RC0LB_0RD0RG_1LE1RA_1LB0RD_1RE0LC_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40328052). vm_cast_no_check (eq_refl (Some true)). Qed.
