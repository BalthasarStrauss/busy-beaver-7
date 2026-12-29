(* BSIM7_2422.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2422) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=1101018500 ops=16261685 p=12 *)
Lemma bsim_2422_00 : ~ halts (TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_0RF1RC_0LB0RG_1RG---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 16261701). vm_cast_no_check (eq_refl (Some false)). Qed.
