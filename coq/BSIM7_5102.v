(* BSIM7_5102.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5102) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68707510490651 ops=22924685 p=7 *)
Lemma bsim_5102_00 : halts (TM_from_str "1RB1RG_1RC0LF_0LD0RB_1RE0RD_1LB1RA_0LE0LF_0RA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22924701). vm_cast_no_check (eq_refl (Some true)). Qed.
