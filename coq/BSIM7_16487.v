(* BSIM7_16487.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16487) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56818813532 ops=22012336 p=12 *)
Lemma bsim_16487_00 : halts (TM_from_str "1RB1LF_1RC0RA_0RD0LG_1RE0LA_1LB---_1LG1LA_1LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22012352). vm_cast_no_check (eq_refl (Some true)). Qed.
