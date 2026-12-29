(* BSIM7_1698.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1698) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22254934850 ops=4105936 p=8 *)
Lemma bsim_1698_00 : halts (TM_from_str "1RB1RG_1RC0RC_1RD0LE_1LC0RA_0RF0LC_1RA---_0RD0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 4105952). vm_cast_no_check (eq_refl (Some true)). Qed.
