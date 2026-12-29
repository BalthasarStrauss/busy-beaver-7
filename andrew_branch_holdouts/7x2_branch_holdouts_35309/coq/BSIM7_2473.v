(* BSIM7_2473.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2473) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1003220677 ops=17138515 p=7 *)
Lemma bsim_2473_00 : ~ halts (TM_from_str "1RB1LD_1LC0LF_0LG0LD_1RE1LB_1RA---_0LD0RA_1LA1RC") c0.
Proof. apply (accel_nonhalts _ 7 (N.to_nat 200000) 17138531). vm_cast_no_check (eq_refl (Some false)). Qed.
