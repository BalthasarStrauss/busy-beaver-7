(* BSIM7_18453.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18453) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23994339765427 ops=23314192 p=10 *)
Lemma bsim_18453_00 : halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_---0LE_1RA1RF_1RE1RG_1RD0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23314208). vm_cast_no_check (eq_refl (Some true)). Qed.
