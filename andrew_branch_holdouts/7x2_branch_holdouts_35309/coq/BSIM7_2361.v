(* BSIM7_2361.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2361) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10293552053 ops=14457768 p=12 *)
Lemma bsim_2361_00 : halts (TM_from_str "1RB1LG_1LC1RA_---1LD_1RE0RA_1RC1RF_0RD1RB_0LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 14457784). vm_cast_no_check (eq_refl (Some true)). Qed.
