(* BSIM7_11995.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11995) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66282116105 ops=27210775 p=12 *)
Lemma bsim_11995_00 : halts (TM_from_str "1RB1RC_1RC0RG_0RD0LF_1LE0LA_0LD---_1LG1LC_1RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27210791). vm_cast_no_check (eq_refl (Some true)). Qed.
