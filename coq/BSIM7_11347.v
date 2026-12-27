(* BSIM7_11347.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11347) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63901661404 ops=46979914 p=6 *)
Lemma bsim_11347_00 : halts (TM_from_str "1RB0RA_1RC1RF_1LD0LF_1RA0LE_0LD1RC_0RG0RD_1LB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 46979930). vm_cast_no_check (eq_refl (Some true)). Qed.
