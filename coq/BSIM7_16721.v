(* BSIM7_16721.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16721) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80909739860133 ops=20231929 p=12 *)
Lemma bsim_16721_00 : halts (TM_from_str "1RB1LB_0LC0RF_1LE0RD_1RC1LG_0LF1LA_0LA0RB_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20231945). vm_cast_no_check (eq_refl (Some true)). Qed.
