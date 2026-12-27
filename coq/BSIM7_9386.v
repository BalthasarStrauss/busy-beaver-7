(* BSIM7_9386.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9386) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=266896057919909 ops=42166699 p=12 *)
Lemma bsim_9386_00 : halts (TM_from_str "1RB1LB_1RC0LB_1RD1LE_0RE1RF_0LF0RC_1LB1RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42166715). vm_cast_no_check (eq_refl (Some true)). Qed.
