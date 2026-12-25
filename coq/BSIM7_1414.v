(* BSIM7_1414.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1414) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9944912969360 ops=21556007 p=10 *)
Lemma bsim_1414_00 : halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0LC0RG_1RF1RA_0RG1RE_1LD0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21556023). vm_cast_no_check (eq_refl (Some true)). Qed.
