(* BSIM7_5135.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5135) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35218664873 ops=79470718 p=12 *)
Lemma bsim_5135_00 : halts (TM_from_str "1RB---_0RC1LC_1RD1RA_0RE0RA_0LF0RD_1LG0LF_0LB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 79470734). vm_cast_no_check (eq_refl (Some true)). Qed.
