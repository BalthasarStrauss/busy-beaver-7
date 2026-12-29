(* BSIM7_4137.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4137) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8818114826003 ops=44716643 p=6 *)
Lemma bsim_4137_00 : halts (TM_from_str "1RB0RC_1RC0RG_0RD0LC_1LE1RF_1LC---_1RE0RA_0RB1LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44716659). vm_cast_no_check (eq_refl (Some true)). Qed.
