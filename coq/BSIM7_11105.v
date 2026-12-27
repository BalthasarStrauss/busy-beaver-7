(* BSIM7_11105.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11105) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68372927942 ops=32644168 p=6 *)
Lemma bsim_11105_00 : halts (TM_from_str "1RB1LE_0LC0RA_1LE1RD_1RC1RF_0RD0LF_0RB1RG_0LE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32644184). vm_cast_no_check (eq_refl (Some true)). Qed.
