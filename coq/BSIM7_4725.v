(* BSIM7_4725.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4725) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=186606130407805 ops=33906110 p=10 *)
Lemma bsim_4725_00 : halts (TM_from_str "1RB1LB_1LC1RG_1LD0RC_0LE1LE_0RF1LA_1RA---_1RB1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33906126). vm_cast_no_check (eq_refl (Some true)). Qed.
