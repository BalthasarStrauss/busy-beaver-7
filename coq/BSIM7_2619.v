(* BSIM7_2619.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2619) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51099912983309 ops=30723875 p=12 *)
Lemma bsim_2619_00 : halts (TM_from_str "1RB0LF_1LC1RE_0RD0LC_0LB1LA_0RA0RG_1RD---_1LB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30723891). vm_cast_no_check (eq_refl (Some true)). Qed.
