(* BSIM7_6353.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6353) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55912674594515 ops=35976065 p=12 *)
Lemma bsim_6353_00 : halts (TM_from_str "1RB1RF_1RC1RB_0RD1RG_1LE1LF_0LF0LE_0RB1LE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35976081). vm_cast_no_check (eq_refl (Some true)). Qed.
