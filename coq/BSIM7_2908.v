(* BSIM7_2908.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2908) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66896560912571 ops=20002325 p=12 *)
Lemma bsim_2908_00 : halts (TM_from_str "1RB0RE_1LC1RG_1RD0LC_1LA0RF_1RA0LB_1LE---_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20002341). vm_cast_no_check (eq_refl (Some true)). Qed.
