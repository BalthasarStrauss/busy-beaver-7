(* BSIM7_14801.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14801) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66375703187 ops=25908141 p=12 *)
Lemma bsim_14801_00 : halts (TM_from_str "1RB0RF_1RC1LF_1RD1RA_1LE1RG_---0LB_1LB0RD_1LG0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25908157). vm_cast_no_check (eq_refl (Some true)). Qed.
