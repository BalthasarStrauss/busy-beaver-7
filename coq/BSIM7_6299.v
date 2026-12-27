(* BSIM7_6299.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6299) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37173598400 ops=25778787 p=12 *)
Lemma bsim_6299_00 : halts (TM_from_str "1RB1RB_1RC---_1LD1LE_0RF1LC_0RD0LC_1RG1RF_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25778803). vm_cast_no_check (eq_refl (Some true)). Qed.
