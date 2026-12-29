(* BSIM7_11866.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11866) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=285756843383 ops=30990437 p=10 *)
Lemma bsim_11866_00 : halts (TM_from_str "1RB1LG_1RC0RB_1LD1RB_1LA1LE_0LF0LA_0LD1LF_---1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30990453). vm_cast_no_check (eq_refl (Some true)). Qed.
