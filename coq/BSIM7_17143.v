(* BSIM7_17143.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17143) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60610659222522 ops=23418186 p=12 *)
Lemma bsim_17143_00 : halts (TM_from_str "1RB1LE_1RC0RC_1LD0RB_1LA0LC_1LF1LA_0LG0RD_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23418202). vm_cast_no_check (eq_refl (Some true)). Qed.
