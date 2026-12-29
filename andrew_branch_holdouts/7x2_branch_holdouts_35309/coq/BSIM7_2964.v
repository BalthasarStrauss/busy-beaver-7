(* BSIM7_2964.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2964) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36110675863 ops=26151919 p=12 *)
Lemma bsim_2964_00 : halts (TM_from_str "1RB0LD_0RC1RB_0LD1RF_1LE---_1RA0LF_1LG0RC_0LE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26151935). vm_cast_no_check (eq_refl (Some true)). Qed.
