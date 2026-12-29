(* BSIM7_6746.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6746) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=691948866115 ops=192460481 p=6 *)
Lemma bsim_6746_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_0RA1RG_1RA1RD_1RC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 192460497). vm_cast_no_check (eq_refl (Some true)). Qed.
