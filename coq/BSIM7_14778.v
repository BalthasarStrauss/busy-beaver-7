(* BSIM7_14778.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14778) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79549514585 ops=23182104 p=12 *)
Lemma bsim_14778_00 : halts (TM_from_str "1RB0LD_0LC0RD_1RA1LC_0RG1LE_1RF1LA_---1RA_0LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23182120). vm_cast_no_check (eq_refl (Some true)). Qed.
