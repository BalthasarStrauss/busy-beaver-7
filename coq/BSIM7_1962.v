(* BSIM7_1962.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1962) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98344260178 ops=28305402 p=12 *)
Lemma bsim_1962_00 : halts (TM_from_str "1RB1LB_0LC0RD_1LA0LB_1RE1LF_1RC0RE_0LD1LG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28305418). vm_cast_no_check (eq_refl (Some true)). Qed.
