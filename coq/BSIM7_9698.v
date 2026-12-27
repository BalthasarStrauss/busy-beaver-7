(* BSIM7_9698.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9698) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51001487242454 ops=34896521 p=12 *)
Lemma bsim_9698_00 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_0LA1RD_1RC1LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34896537). vm_cast_no_check (eq_refl (Some true)). Qed.
