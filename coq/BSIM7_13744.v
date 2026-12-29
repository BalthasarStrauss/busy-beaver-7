(* BSIM7_13744.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13744) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127245986991397 ops=20306528 p=12 *)
Lemma bsim_13744_00 : halts (TM_from_str "1RB0RB_1RC1RB_0RD1RE_0LE1RD_1LF1RG_0RG0LF_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
