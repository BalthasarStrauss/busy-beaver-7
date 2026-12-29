(* BSIM7_11745.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11745) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60666294816 ops=26426131 p=12 *)
Lemma bsim_11745_00 : halts (TM_from_str "1RB---_1LC1LC_1LD1LB_1RE0RF_1RF0RD_0RG0LB_1RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26426147). vm_cast_no_check (eq_refl (Some true)). Qed.
