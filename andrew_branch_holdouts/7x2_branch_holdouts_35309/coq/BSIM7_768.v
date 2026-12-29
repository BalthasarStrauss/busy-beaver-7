(* BSIM7_768.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 768) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123122941502 ops=1512874 p=12 *)
Lemma bsim_768_00 : halts (TM_from_str "1RB0RA_1LC0LC_0LD0RD_1RA1LE_1LC1LF_0LE0LG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1512890). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92340964906 ops=1512875 p=12 *)
Lemma bsim_768_01 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_1LE1LF_0LA0RA_0LD0LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1512891). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92340964906 ops=1512875 p=12 *)
Lemma bsim_768_02 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_1LE1LF_0LA0RA_0LD1LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1512891). vm_cast_no_check (eq_refl (Some true)). Qed.
