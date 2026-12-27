(* BSIM7_11320.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11320) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=272409437579 ops=46824402 p=9 *)
Lemma bsim_11320_00 : halts (TM_from_str "1RB0RG_1RC0RD_1LD1LB_1RE0LC_1RF1RF_1RA1RC_1RF---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 46824418). vm_cast_no_check (eq_refl (Some true)). Qed.
