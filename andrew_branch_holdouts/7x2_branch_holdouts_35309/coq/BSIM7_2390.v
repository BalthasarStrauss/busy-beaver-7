(* BSIM7_2390.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2390) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=691991752 ops=15351294 p=12 *)
Lemma bsim_2390_00 : ~ halts (TM_from_str "1RB1RG_1LC0RE_0LD0RD_1RE0LB_1RF1RA_0RB1RD_0LA---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 15351310). vm_cast_no_check (eq_refl (Some false)). Qed.
