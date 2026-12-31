(* BSIM7_18644.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18644) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76016617850502 ops=24148635 p=12 *)
Lemma bsim_18644_00 : halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0RE0RF_0LA1RB_0LE1LG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24148651). vm_cast_no_check (eq_refl (Some true)). Qed.
