(* BSIM7_6166.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6166) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86444278422 ops=94597068 p=4 *)
Lemma bsim_6166_00 : halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_0RC0RA_1LD1RF_---0RG_1LB1RE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 94597084). vm_cast_no_check (eq_refl (Some true)). Qed.
