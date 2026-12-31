(* BSIM7_17415.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17415) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21783579050814 ops=23921417 p=7 *)
Lemma bsim_17415_00 : halts (TM_from_str "1RB0RF_1RC0LB_1RD0RG_1LE1LF_0RA1LB_---1RC_1RA1RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23921433). vm_cast_no_check (eq_refl (Some true)). Qed.
