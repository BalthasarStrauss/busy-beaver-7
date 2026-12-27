(* BSIM7_10223.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10223) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101037737755308 ops=43814422 p=12 *)
Lemma bsim_10223_00 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1RB1RD_0LG---_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43814438). vm_cast_no_check (eq_refl (Some true)). Qed.
