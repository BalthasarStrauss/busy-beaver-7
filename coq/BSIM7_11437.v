(* BSIM7_11437.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11437) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12712296310211 ops=47377894 p=12 *)
Lemma bsim_11437_00 : halts (TM_from_str "1RB0LB_1LC0RG_0LE1LD_0RA1RE_0RF1LA_1RD0RF_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47377910). vm_cast_no_check (eq_refl (Some true)). Qed.
