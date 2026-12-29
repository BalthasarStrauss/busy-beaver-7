(* BSIM7_13125.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13125) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87960972166111 ops=22086644 p=12 *)
Lemma bsim_13125_00 : halts (TM_from_str "1RB1RG_1RC0RA_1LD1RF_1RF0LE_1RA1LC_1RA1LD_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22086660). vm_cast_no_check (eq_refl (Some true)). Qed.
