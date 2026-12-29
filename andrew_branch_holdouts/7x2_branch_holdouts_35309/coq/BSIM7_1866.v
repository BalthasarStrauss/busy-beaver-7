(* BSIM7_1866.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1866) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=838829085 ops=6702443 p=11 *)
Lemma bsim_1866_00 : ~ halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RE0RB_1RA0RC_0LD1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 11 (N.to_nat 200000) 6702459). vm_cast_no_check (eq_refl (Some false)). Qed.
