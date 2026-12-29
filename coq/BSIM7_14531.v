(* BSIM7_14531.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14531) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13761462718044 ops=24712044 p=12 *)
Lemma bsim_14531_00 : halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_1LE---_0LF1LF_1RA0LE_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24712060). vm_cast_no_check (eq_refl (Some true)). Qed.
