(* BSIM7_6735.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6735) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=681067181309092 ops=190687676 p=12 *)
Lemma bsim_6735_00 : halts (TM_from_str "1RB0LE_1RC0RA_0RD0RF_1RE0RG_1LA0LE_0RE---_0RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 190687692). vm_cast_no_check (eq_refl (Some true)). Qed.
