(* BSIM7_2467.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2467) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9749325406227 ops=16784801 p=12 *)
Lemma bsim_2467_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1RB_1RE0LE_---0LF_0LA1LF_1LF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 16784817). vm_cast_no_check (eq_refl (Some true)). Qed.
