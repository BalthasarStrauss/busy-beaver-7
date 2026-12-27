(* BSIM7_5157.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5157) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49139548426405 ops=29752861 p=6 *)
Lemma bsim_5157_00 : halts (TM_from_str "1RB1LG_1RC0LG_0RD1RA_0RE1RB_1LF---_1LF1LG_0LB0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 29752877). vm_cast_no_check (eq_refl (Some true)). Qed.
