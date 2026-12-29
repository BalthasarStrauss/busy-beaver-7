(* BSIM7_1109.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1109) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1154873631571 ops=2281419 p=12 *)
Lemma bsim_1109_00 : halts (TM_from_str "1RB0RF_0RC1RD_1LD1RC_1LE0RB_1RA0LE_1RG1RE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2281435). vm_cast_no_check (eq_refl (Some true)). Qed.
