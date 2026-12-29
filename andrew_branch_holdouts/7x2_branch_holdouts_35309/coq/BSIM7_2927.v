(* BSIM7_2927.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2927) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36110675862 ops=26151919 p=12 *)
Lemma bsim_2927_00 : halts (TM_from_str "1RB---_0RC1RB_0LD1RF_1LE---_0RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26151935). vm_cast_no_check (eq_refl (Some true)). Qed.
