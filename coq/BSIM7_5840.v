(* BSIM7_5840.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5840) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134329743064054 ops=34697351 p=12 *)
Lemma bsim_5840_00 : halts (TM_from_str "1RB0RF_1LC0RG_0RD0LC_1LB1LE_1RA1RC_0RE1RF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34697367). vm_cast_no_check (eq_refl (Some true)). Qed.
