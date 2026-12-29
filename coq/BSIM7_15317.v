(* BSIM7_15317.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15317) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42599334378 ops=23486897 p=12 *)
Lemma bsim_15317_00 : halts (TM_from_str "1RB1LG_1RC1RD_1LB0RB_---1RE_1LF1RG_1LA1LF_1LB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23486913). vm_cast_no_check (eq_refl (Some true)). Qed.
