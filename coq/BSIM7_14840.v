(* BSIM7_14840.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14840) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40261847934627 ops=20537675 p=10 *)
Lemma bsim_14840_00 : halts (TM_from_str "1RB0LF_1RC1RG_0RD0RA_1RE1RD_1RF1RC_0LB0LA_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20537691). vm_cast_no_check (eq_refl (Some true)). Qed.
