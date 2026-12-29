(* BSIM7_12413.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12413) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=365275919127789 ops=40323573 p=12 *)
Lemma bsim_12413_00 : halts (TM_from_str "1RB1RC_1RC0LB_1LD1RE_0LA1LB_1RF0RC_0RA0RG_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40323589). vm_cast_no_check (eq_refl (Some true)). Qed.
