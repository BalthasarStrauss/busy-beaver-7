(* BSIM7_11741.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11741) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=129084953128759 ops=25911128 p=12 *)
Lemma bsim_11741_00 : halts (TM_from_str "1RB0LE_1LC1RC_1LD0RB_---1LA_1RF1LG_1LF0LA_0LB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25911144). vm_cast_no_check (eq_refl (Some true)). Qed.
