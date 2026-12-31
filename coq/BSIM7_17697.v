(* BSIM7_17697.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17697) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760931443602 ops=20306528 p=12 *)
Lemma bsim_17697_00 : halts (TM_from_str "1RB0LF_0LC0RB_1RF1RD_0LE1LA_0RA1LE_1LG---_1LD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
