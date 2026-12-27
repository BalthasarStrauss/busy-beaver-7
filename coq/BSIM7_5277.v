(* BSIM7_5277.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5277) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19147089623159 ops=30858517 p=8 *)
Lemma bsim_5277_00 : halts (TM_from_str "1RB0LF_1RC0LD_0RD1RG_0LE1LE_0LA---_1LA0RG_1RF0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30858533). vm_cast_no_check (eq_refl (Some true)). Qed.
