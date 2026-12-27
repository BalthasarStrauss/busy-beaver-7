(* BSIM7_10538.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10538) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28395629328 ops=20980753 p=10 *)
Lemma bsim_10538_00 : halts (TM_from_str "1RB0LB_0LC0LF_1RD0RD_1RE0RB_1LA0RG_1RC1LF_---0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20980769). vm_cast_no_check (eq_refl (Some true)). Qed.
