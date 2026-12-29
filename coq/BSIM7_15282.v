(* BSIM7_15282.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15282) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64434836982741 ops=26399347 p=8 *)
Lemma bsim_15282_00 : halts (TM_from_str "1RB1RD_0RC0RF_1RD0RC_1LE1RA_0LA0LE_0LC0RG_0RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26399363). vm_cast_no_check (eq_refl (Some true)). Qed.
