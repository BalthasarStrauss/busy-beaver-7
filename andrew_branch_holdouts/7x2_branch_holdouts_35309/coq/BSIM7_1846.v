(* BSIM7_1846.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1846) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1006068975 ops=6386963 p=12 *)
Lemma bsim_1846_00 : ~ halts (TM_from_str "1RB0RC_1LA1RD_0RG1LB_1RE0RB_1LF0LG_---1LE_0LE1LC") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 6386979). vm_cast_no_check (eq_refl (Some false)). Qed.
