(* BSIM7_9132.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9132) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36904843582819 ops=28854455 p=8 *)
Lemma bsim_9132_00 : halts (TM_from_str "1RB0RG_1LC1LE_1RD0LC_1LB0RA_1LF0LA_1RA---_0LB0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28854471). vm_cast_no_check (eq_refl (Some true)). Qed.
