(* BSIM7_8389.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8389) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5745306811718 ops=39425992 p=10 *)
Lemma bsim_8389_00 : halts (TM_from_str "1RB0LD_1RC1RF_1LA0RD_1RF0LE_0LB0LG_1RA---_0RD0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39426008). vm_cast_no_check (eq_refl (Some true)). Qed.
