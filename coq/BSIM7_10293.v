(* BSIM7_10293.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10293) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153096966972465 ops=43929369 p=10 *)
Lemma bsim_10293_00 : halts (TM_from_str "1RB0RE_1RC0LB_1LD1RA_0LA1LB_1RF0RC_1RA0RG_---0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 43929385). vm_cast_no_check (eq_refl (Some true)). Qed.
