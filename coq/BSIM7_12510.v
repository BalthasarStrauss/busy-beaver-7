(* BSIM7_12510.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12510) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33648339025 ops=30184530 p=3 *)
Lemma bsim_12510_00 : halts (TM_from_str "1RB1RC_1LC0RA_1RG0RD_1LF0LE_1LF---_1LC1LB_0RE1RA") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 30184546). vm_cast_no_check (eq_refl (Some true)). Qed.
