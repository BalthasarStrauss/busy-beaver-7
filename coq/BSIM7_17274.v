(* BSIM7_17274.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17274) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32365279254102 ops=24217348 p=7 *)
Lemma bsim_17274_00 : halts (TM_from_str "1RB1LE_1LC0RB_1RC0LD_1LA0RA_1RF---_0LG1LF_0LA1RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24217364). vm_cast_no_check (eq_refl (Some true)). Qed.
