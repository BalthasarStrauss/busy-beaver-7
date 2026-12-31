(* BSIM7_18099.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18099) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25020102321412 ops=21126457 p=12 *)
Lemma bsim_18099_00 : halts (TM_from_str "1RB0RD_0RC1RA_1RD---_1LE1RG_1RA0LF_0LE1LF_1RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21126473). vm_cast_no_check (eq_refl (Some true)). Qed.
