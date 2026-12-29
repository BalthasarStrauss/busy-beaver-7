(* BSIM7_11801.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11801) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54946862084 ops=25169013 p=12 *)
Lemma bsim_11801_00 : halts (TM_from_str "1RB1RD_0LC0RC_1LC1LA_0RG0LE_1RF1LE_---0RA_1LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25169029). vm_cast_no_check (eq_refl (Some true)). Qed.
