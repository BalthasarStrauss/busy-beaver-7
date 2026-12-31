(* BSIM7_16061.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16061) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53431691302794 ops=21751937 p=12 *)
Lemma bsim_16061_00 : halts (TM_from_str "1RB0LB_1RC1RF_1LD0LG_1LF0LE_1LC0RC_1LA0RF_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21751953). vm_cast_no_check (eq_refl (Some true)). Qed.
