(* BSIM7_7823.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7823) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117411502848801 ops=31734777 p=12 *)
Lemma bsim_7823_00 : halts (TM_from_str "1RB---_1LC1RC_1RD0LC_1RE0LB_0RF0RB_1LB0RG_0RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31734793). vm_cast_no_check (eq_refl (Some true)). Qed.
