(* BSIM7_16943.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16943) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2539039259025 ops=23390217 p=10 *)
Lemma bsim_16943_00 : halts (TM_from_str "1RB1LA_0RC1LF_0RD1RC_1LD1LE_1LB0LA_---0LG_0LA0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23390233). vm_cast_no_check (eq_refl (Some true)). Qed.
