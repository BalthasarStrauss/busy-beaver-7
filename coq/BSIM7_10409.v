(* BSIM7_10409.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10409) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39366075481915 ops=44443312 p=7 *)
Lemma bsim_10409_00 : halts (TM_from_str "1RB0LB_0RC1RF_0RD0LG_1LE1RA_1LC0LE_1RC---_1RB0LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 44443328). vm_cast_no_check (eq_refl (Some true)). Qed.
