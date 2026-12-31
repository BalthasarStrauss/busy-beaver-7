(* BSIM7_17243.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17243) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16693698814198 ops=23016874 p=12 *)
Lemma bsim_17243_00 : halts (TM_from_str "1RB0RF_1LC1LF_1RD0LB_0RG0RE_1RA1RF_1RE0RC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23016890). vm_cast_no_check (eq_refl (Some true)). Qed.
