(* BSIM7_2306.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2306) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51360614317699 ops=32158571 p=12 *)
Lemma bsim_2306_00 : halts (TM_from_str "1RB0LB_1RC---_1RD0RC_1LE0LG_1RC1LF_1LG0LA_0LE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32158587). vm_cast_no_check (eq_refl (Some true)). Qed.
