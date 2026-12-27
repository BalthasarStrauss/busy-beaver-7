(* BSIM7_8304.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8304) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30907330421923 ops=39022881 p=12 *)
Lemma bsim_8304_00 : halts (TM_from_str "1RB0LF_1RC0RG_0RD---_1LE1RA_1LD1LA_1RA0LA_1RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39022897). vm_cast_no_check (eq_refl (Some true)). Qed.
