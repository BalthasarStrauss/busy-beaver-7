(* BSIM7_16905.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16905) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22516552286781 ops=20737167 p=12 *)
Lemma bsim_16905_00 : halts (TM_from_str "1RB0RF_1LC0RG_1RE0LD_1LB0LB_0RE0RA_0LC1LF_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20737183). vm_cast_no_check (eq_refl (Some true)). Qed.
