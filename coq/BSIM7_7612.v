(* BSIM7_7612.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7612) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=19740288976 ops=25912143 p=11 *)
Lemma bsim_7612_00 : ~ halts (TM_from_str "1RB1LD_1RC1LB_0LD0RE_1LG0LB_0RF1RE_1LF0LA_---1RE") c0.
Proof. apply (accel_nonhalts _ 11 (N.to_nat 200000) 25912159). vm_cast_no_check (eq_refl (Some false)). Qed.
