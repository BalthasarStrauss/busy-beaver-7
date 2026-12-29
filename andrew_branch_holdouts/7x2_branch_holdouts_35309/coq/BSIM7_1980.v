(* BSIM7_1980.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1980) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3164338253483 ops=7956288 p=12 *)
Lemma bsim_1980_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA---_1RF0LG_0LA1LF_0LE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7956304). vm_cast_no_check (eq_refl (Some true)). Qed.
