(* BSIM7_7217.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7217) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144575547981710 ops=20849169 p=12 *)
Lemma bsim_7217_00 : halts (TM_from_str "1RB1LE_1LC0RD_1LA1LB_1RD1RC_0LB0LF_0LG---_0LB1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20849185). vm_cast_no_check (eq_refl (Some true)). Qed.
