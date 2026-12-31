(* BSIM7_18081.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18081) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68630482594052 ops=21339406 p=12 *)
Lemma bsim_18081_00 : halts (TM_from_str "1RB0LG_0RC0LD_0RD1RE_1LB1LF_1RD0RB_0LA1LA_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21339422). vm_cast_no_check (eq_refl (Some true)). Qed.
