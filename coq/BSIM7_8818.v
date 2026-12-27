(* BSIM7_8818.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=165241199416725 ops=40688503 p=10 *)
Lemma bsim_8818_00 : halts (TM_from_str "1RB0LC_1RC0RB_1LD1LG_1RE0LE_1LF1RC_1RC0RE_---1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40688519). vm_cast_no_check (eq_refl (Some true)). Qed.
