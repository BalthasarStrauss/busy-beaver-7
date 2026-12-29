(* BSIM7_12146.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113414535625 ops=28326282 p=12 *)
Lemma bsim_12146_00 : halts (TM_from_str "1RB1LE_0RC0RA_1LC0LD_1RA1LG_0LF0LA_1LA1LB_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28326298). vm_cast_no_check (eq_refl (Some true)). Qed.
