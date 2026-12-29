(* BSIM7_11938.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11938) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51311158457176 ops=21082719 p=12 *)
Lemma bsim_11938_00 : halts (TM_from_str "1RB1RG_1LC0RB_1RA0LD_0LC1RE_0RF---_0LB1RA_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21082735). vm_cast_no_check (eq_refl (Some true)). Qed.
