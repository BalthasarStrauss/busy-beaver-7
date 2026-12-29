(* BSIM7_14736.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14736) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109885235980234 ops=25862327 p=12 *)
Lemma bsim_14736_00 : halts (TM_from_str "1RB0LA_1LC0LG_1RD1LB_1LE0RD_1LF1RB_0LC---_0LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25862343). vm_cast_no_check (eq_refl (Some true)). Qed.
