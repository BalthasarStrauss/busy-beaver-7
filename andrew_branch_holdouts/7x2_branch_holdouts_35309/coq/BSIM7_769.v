(* BSIM7_769.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 769) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92340324298 ops=1512875 p=12 *)
Lemma bsim_769_00 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_1LE1LF_0LA1LE_0LD0LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1512891). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92340324298 ops=1512875 p=12 *)
Lemma bsim_769_01 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_1LE1LF_0LA1LE_0LD1LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1512891). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92341445372 ops=1512875 p=12 *)
Lemma bsim_769_02 : halts (TM_from_str "1RB1LE_0RC0RB_1RD1RB_0LA0RA_1LD1LF_0LE0LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1512891). vm_cast_no_check (eq_refl (Some true)). Qed.
