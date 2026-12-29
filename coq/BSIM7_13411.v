(* BSIM7_13411.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13411) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70570275838149 ops=33632494 p=12 *)
Lemma bsim_13411_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RB1LE_0LF1LC_0LC0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33632510). vm_cast_no_check (eq_refl (Some true)). Qed.
