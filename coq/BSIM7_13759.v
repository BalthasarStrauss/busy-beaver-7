(* BSIM7_13759.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13759) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125697011978 ops=21315373 p=12 *)
Lemma bsim_13759_00 : halts (TM_from_str "1RB0LB_1LC0RF_0RG1LD_1RE1RF_0LA0RD_1RA0LC_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21315389). vm_cast_no_check (eq_refl (Some true)). Qed.
