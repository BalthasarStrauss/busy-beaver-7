(* BSIM7_18104.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18104) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=35498018988 ops=20210323 p=12 *)
Lemma bsim_18104_00 : ~ halts (TM_from_str "1RB0LD_1LC1RD_1LA0LB_0RB0RE_1RF0LB_0RG1RE_0RA---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 20210339). vm_cast_no_check (eq_refl (Some false)). Qed.
