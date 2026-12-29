(* BSIM7_2568.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2568) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=910017687 ops=17707268 p=12 *)
Lemma bsim_2568_00 : ~ halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0LA_0LC1LF_0RB1LG_0RF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 17707284). vm_cast_no_check (eq_refl (Some false)). Qed.
