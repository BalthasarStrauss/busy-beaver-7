(* BSIM7_7419.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7419) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10483174846670 ops=21471850 p=12 *)
Lemma bsim_7419_00 : halts (TM_from_str "1RB1LA_0LC1RG_1RE1RD_0RC---_1RF0RA_1LG0LF_0RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21471866). vm_cast_no_check (eq_refl (Some true)). Qed.
