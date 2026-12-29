(* BSIM7_14913.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14913) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54149849315 ops=26151919 p=12 *)
Lemma bsim_14913_00 : halts (TM_from_str "1RB0RD_1RC1RB_0LD0LA_1RF1LE_---0LF_1LG1RC_1LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26151935). vm_cast_no_check (eq_refl (Some true)). Qed.
