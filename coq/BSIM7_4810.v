(* BSIM7_4810.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4810) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135095524595123 ops=27645542 p=12 *)
Lemma bsim_4810_00 : halts (TM_from_str "1RB0LC_1LC1RF_1RE1LD_0RE1RA_1RA0LB_0RC1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27645558). vm_cast_no_check (eq_refl (Some true)). Qed.
