(* BSIM7_1037.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1037) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=855646368 ops=2139602 p=6 *)
Lemma bsim_1037_00 : ~ halts (TM_from_str "1RB0RD_1RC0LB_1LD1RA_0RE1LB_1LA0RF_0LC1RG_1RE---") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 2139618). vm_cast_no_check (eq_refl (Some false)). Qed.
