(* BSIM7_12601.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12601) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158122145611275 ops=41032903 p=10 *)
Lemma bsim_12601_00 : halts (TM_from_str "1RB1RB_1RC0LE_1RD0RA_1RE0RG_1LA1LF_1LB1LE_---0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 41032919). vm_cast_no_check (eq_refl (Some true)). Qed.
