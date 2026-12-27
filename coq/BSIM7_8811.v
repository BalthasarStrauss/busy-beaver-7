(* BSIM7_8811.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8811) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107041744428649 ops=40653789 p=12 *)
Lemma bsim_8811_00 : halts (TM_from_str "1RB0RD_1LC0LD_1RE1RA_1LC0LE_1LB0RF_1RC0RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40653805). vm_cast_no_check (eq_refl (Some true)). Qed.
