(* BSIM7_5498.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5498) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=86109749778 ops=35184916 p=6 *)
Lemma bsim_5498_00 : ~ halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1RF1RG_1RE---_0RA1RF") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 35184932). vm_cast_no_check (eq_refl (Some false)). Qed.
