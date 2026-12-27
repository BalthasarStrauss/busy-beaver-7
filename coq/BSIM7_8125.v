(* BSIM7_8125.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8125) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48601137677490 ops=36072143 p=9 *)
Lemma bsim_8125_00 : halts (TM_from_str "1RB0LE_0LC1RD_0LA0RD_1LE1RB_1LF0LG_1LA0RC_---1LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 36072159). vm_cast_no_check (eq_refl (Some true)). Qed.
