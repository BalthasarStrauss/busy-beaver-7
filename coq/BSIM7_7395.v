(* BSIM7_7395.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7395) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53214054413 ops=21212404 p=12 *)
Lemma bsim_7395_00 : halts (TM_from_str "1RB1LE_1RC---_1RD1RF_0LA1RC_0LF1RF_0RC1LG_1LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21212420). vm_cast_no_check (eq_refl (Some true)). Qed.
