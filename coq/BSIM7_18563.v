(* BSIM7_18563.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18563) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23778161905149 ops=23567757 p=12 *)
Lemma bsim_18563_00 : halts (TM_from_str "1RB0RD_1RC1RB_1LA0LA_1RF1LE_0LD0LE_0RC0RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23567773). vm_cast_no_check (eq_refl (Some true)). Qed.
