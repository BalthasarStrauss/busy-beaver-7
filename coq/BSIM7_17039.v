(* BSIM7_17039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46725508866190 ops=23584358 p=12 *)
Lemma bsim_17039_00 : halts (TM_from_str "1RB0LE_1RC0RG_1LC1RD_0RA1LE_1RF0LE_0RC---_0RD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23584374). vm_cast_no_check (eq_refl (Some true)). Qed.
