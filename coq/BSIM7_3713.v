(* BSIM7_3713.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3713) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203299422356336 ops=27053634 p=8 *)
Lemma bsim_3713_00 : halts (TM_from_str "1RB0RD_1RC1RA_0LA0RB_1RE---_1RF0LC_1LG0LF_1LC0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27053650). vm_cast_no_check (eq_refl (Some true)). Qed.
