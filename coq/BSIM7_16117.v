(* BSIM7_16117.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16117) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112275843064405 ops=20306528 p=12 *)
Lemma bsim_16117_00 : halts (TM_from_str "1RB0LF_0RC1RD_0LD1RC_1LE0RG_1RF0LE_1RA1RF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
