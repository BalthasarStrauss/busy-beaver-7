(* BSIM7_8026.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8026) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94273864366378 ops=25252170 p=12 *)
Lemma bsim_8026_00 : halts (TM_from_str "1RB1LG_1RC0RB_1LD1RB_1RD1LE_1LF0LB_0LA1LG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25252186). vm_cast_no_check (eq_refl (Some true)). Qed.
