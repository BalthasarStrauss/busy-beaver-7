(* BSIM7_11203.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11203) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145068643614 ops=46546609 p=12 *)
Lemma bsim_11203_00 : halts (TM_from_str "1RB1LE_1RC1LB_0RD0RA_1LD0LB_1RF0LB_---0RG_1RE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46546625). vm_cast_no_check (eq_refl (Some true)). Qed.
