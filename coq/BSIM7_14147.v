(* BSIM7_14147.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14147) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56818808024 ops=22012336 p=12 *)
Lemma bsim_14147_00 : halts (TM_from_str "1RB1LF_1RC0RA_0RD0LG_0RE0LA_1LF---_1LG1LA_1LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22012352). vm_cast_no_check (eq_refl (Some true)). Qed.
