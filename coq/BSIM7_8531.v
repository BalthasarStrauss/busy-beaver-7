(* BSIM7_8531.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8531) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30923851045107 ops=21545107 p=12 *)
Lemma bsim_8531_00 : halts (TM_from_str "1RB0RG_0RC1RA_1LD0RC_0LE0LF_1RA1RF_0LD1LD_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21545123). vm_cast_no_check (eq_refl (Some true)). Qed.
