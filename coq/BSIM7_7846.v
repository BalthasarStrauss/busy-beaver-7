(* BSIM7_7846.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7846) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56029447038 ops=32413605 p=12 *)
Lemma bsim_7846_00 : halts (TM_from_str "1RB0LB_1RC0RD_0RD0RD_1LE1RD_1LA1LF_1LG0LA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32413621). vm_cast_no_check (eq_refl (Some true)). Qed.
