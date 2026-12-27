(* BSIM7_2937.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2937) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16052531593271 ops=22656918 p=10 *)
Lemma bsim_2937_00 : halts (TM_from_str "1RB0RE_1LC1LB_1RD0LB_1RA1RD_1RD1RF_0RG0RC_---1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22656934). vm_cast_no_check (eq_refl (Some true)). Qed.
