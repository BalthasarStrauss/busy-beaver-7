(* BSIM7_16995.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16995) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24937092113 ops=22350628 p=12 *)
Lemma bsim_16995_00 : halts (TM_from_str "1RB1LC_0RC1LF_1RD0LA_1RE1RC_1LB1LE_---0LG_1RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22350644). vm_cast_no_check (eq_refl (Some true)). Qed.
