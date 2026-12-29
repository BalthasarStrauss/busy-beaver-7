(* BSIM7_12665.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12665) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=45250109244 ops=26790963 p=12 *)
Lemma bsim_12665_00 : ~ halts (TM_from_str "1RB1LF_1LC0RA_0LG1RD_0RC1RE_1LA0RF_0LA0LB_0RD---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 26790979). vm_cast_no_check (eq_refl (Some false)). Qed.
