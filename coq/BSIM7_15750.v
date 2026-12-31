(* BSIM7_15750.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15750) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72135515675579 ops=27395163 p=12 *)
Lemma bsim_15750_00 : halts (TM_from_str "1RB---_0RC1RF_1RD1RB_1LE1RA_1LF0LE_0RG1LG_1RC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27395179). vm_cast_no_check (eq_refl (Some true)). Qed.
