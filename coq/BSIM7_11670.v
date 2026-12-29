(* BSIM7_11670.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11670) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50686605615 ops=47543011 p=6 *)
Lemma bsim_11670_00 : halts (TM_from_str "1RB1RG_1LC0RF_---1RD_1LC1LE_1LG1LA_1RA0RG_1RA0LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 47543027). vm_cast_no_check (eq_refl (Some true)). Qed.
