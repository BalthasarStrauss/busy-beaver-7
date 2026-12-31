(* BSIM7_16877.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16877) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40157421547304 ops=23230046 p=12 *)
Lemma bsim_16877_00 : halts (TM_from_str "1RB0RG_1LC0RC_1RE1LD_0LB1LB_1RA0RF_0RE0LB_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23230062). vm_cast_no_check (eq_refl (Some true)). Qed.
