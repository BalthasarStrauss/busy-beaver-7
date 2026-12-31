(* BSIM7_16099.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16099) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17409690554189 ops=20193232 p=12 *)
Lemma bsim_16099_00 : halts (TM_from_str "1RB0LD_1LC0LB_1RD1LB_1RE1LD_1RA1RF_0RG0RD_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20193248). vm_cast_no_check (eq_refl (Some true)). Qed.
