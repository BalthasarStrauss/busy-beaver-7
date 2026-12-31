(* BSIM7_16843.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16843) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11108263236429 ops=23123180 p=12 *)
Lemma bsim_16843_00 : halts (TM_from_str "1RB1LF_0LC0RB_1RD1LC_1RB1RE_0LB0LA_1LG0LA_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23123196). vm_cast_no_check (eq_refl (Some true)). Qed.
