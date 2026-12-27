(* BSIM7_8665.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8665) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=210304179703 ops=40318000 p=12 *)
Lemma bsim_8665_00 : halts (TM_from_str "1RB0LE_1LC0RF_1RC1RD_1LE0RB_1LG0LC_1LF1LA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40318016). vm_cast_no_check (eq_refl (Some true)). Qed.
