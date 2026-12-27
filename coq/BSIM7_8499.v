(* BSIM7_8499.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8499) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=365452858635 ops=40152854 p=7 *)
Lemma bsim_8499_00 : halts (TM_from_str "1RB1RA_0RC1RG_0RD0RF_1LD1LE_1RC0LE_---1RB_1RE0LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40152870). vm_cast_no_check (eq_refl (Some true)). Qed.
