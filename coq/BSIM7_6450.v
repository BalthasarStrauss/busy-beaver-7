(* BSIM7_6450.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6450) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22803334166 ops=30182353 p=7 *)
Lemma bsim_6450_00 : halts (TM_from_str "1RB0RA_1RC0LA_1LD1RB_1RF0LE_1LF0LB_1LA0LG_---1LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30182369). vm_cast_no_check (eq_refl (Some true)). Qed.
