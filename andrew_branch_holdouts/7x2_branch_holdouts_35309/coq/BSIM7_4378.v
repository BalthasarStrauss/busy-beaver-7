(* BSIM7_4378.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4378) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27597206565425 ops=49284114 p=12 *)
Lemma bsim_4378_00 : halts (TM_from_str "1RB---_1RC0LF_0RD1RG_1RE0RG_1LB0RA_1LB1LF_0RB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49284130). vm_cast_no_check (eq_refl (Some true)). Qed.
