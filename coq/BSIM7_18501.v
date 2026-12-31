(* BSIM7_18501.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18501) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31052216866752 ops=22643008 p=12 *)
Lemma bsim_18501_00 : halts (TM_from_str "1RB1RF_1LC0LB_1RD0LB_1RE0RC_0RA1RE_0RD1RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22643024). vm_cast_no_check (eq_refl (Some true)). Qed.
