(* BSIM7_6027.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6027) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85256949573164 ops=37080592 p=6 *)
Lemma bsim_6027_00 : halts (TM_from_str "1RB0RD_1RC1RG_1LD---_1RA0LE_0LF0LB_0RD1RF_1LE0RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 37080608). vm_cast_no_check (eq_refl (Some true)). Qed.
