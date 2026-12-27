(* BSIM7_3098.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3098) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156773280824969 ops=37168422 p=8 *)
Lemma bsim_3098_00 : halts (TM_from_str "1RB1LE_0RC1LA_1LD0RF_1LA0LG_0LF---_1RC0RD_1LB0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37168438). vm_cast_no_check (eq_refl (Some true)). Qed.
