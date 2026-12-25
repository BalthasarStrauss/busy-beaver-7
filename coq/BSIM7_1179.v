(* BSIM7_1179.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1179) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20875740544192 ops=21775793 p=12 *)
Lemma bsim_1179_00 : halts (TM_from_str "1RB0RD_1RC1RE_1RD0RA_0LE1LG_0RF1LF_1LB0LF_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21775809). vm_cast_no_check (eq_refl (Some true)). Qed.
