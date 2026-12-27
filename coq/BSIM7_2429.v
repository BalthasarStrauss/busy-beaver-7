(* BSIM7_2429.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2429) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26386048386726 ops=33589025 p=12 *)
Lemma bsim_2429_00 : halts (TM_from_str "1RB0RF_1LC0LB_1RD1LB_1RE1LD_0RA0RD_1RG1RA_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33589041). vm_cast_no_check (eq_refl (Some true)). Qed.
