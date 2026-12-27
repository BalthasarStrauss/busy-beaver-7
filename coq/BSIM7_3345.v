(* BSIM7_3345.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3345) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56292317697286 ops=38313508 p=12 *)
Lemma bsim_3345_00 : halts (TM_from_str "1RB---_1RC1RB_1LD0RG_0LA0LE_1LA1LF_1LC1RD_1LG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38313524). vm_cast_no_check (eq_refl (Some true)). Qed.
