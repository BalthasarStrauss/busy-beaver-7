(* BSIM7_15484.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15484) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19563131481425 ops=23417355 p=12 *)
Lemma bsim_15484_00 : halts (TM_from_str "1RB1LF_1RC1RE_0RD0RE_1LB0RG_1LF1RB_0LA0LF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23417371). vm_cast_no_check (eq_refl (Some true)). Qed.
