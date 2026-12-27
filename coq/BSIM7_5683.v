(* BSIM7_5683.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5683) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22274572762368 ops=35943326 p=8 *)
Lemma bsim_5683_00 : halts (TM_from_str "1RB0RG_0RC1RA_1LC0RD_0LE0LD_1RA1RF_1LD0RC_0RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35943342). vm_cast_no_check (eq_refl (Some true)). Qed.
