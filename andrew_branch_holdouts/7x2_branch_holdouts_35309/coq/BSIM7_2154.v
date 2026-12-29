(* BSIM7_2154.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2154) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=849350012 ops=9727577 p=12 *)
Lemma bsim_2154_00 : ~ halts (TM_from_str "1RB0RB_1LC0RD_1RE0LD_0RE0RF_0LB0RA_0LE1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 9727593). vm_cast_no_check (eq_refl (Some false)). Qed.
