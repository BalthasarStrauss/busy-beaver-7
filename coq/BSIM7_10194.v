(* BSIM7_10194.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10194) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=233296613214715 ops=42237420 p=12 *)
Lemma bsim_10194_00 : halts (TM_from_str "1RB0RA_0LC1RG_1RE0RD_1LC---_0RA1LF_0LC0LF_0RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42237436). vm_cast_no_check (eq_refl (Some true)). Qed.
