(* BSIM7_14879.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14879) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86876110790958 ops=24148635 p=12 *)
Lemma bsim_14879_00 : halts (TM_from_str "1RB---_1LC0RB_1LE1LD_1RB0LG_0RF0LF_0LD1RB_1RC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24148651). vm_cast_no_check (eq_refl (Some true)). Qed.
