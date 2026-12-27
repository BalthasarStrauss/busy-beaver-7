(* BSIM7_10539.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10539) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75746679889 ops=21071252 p=12 *)
Lemma bsim_10539_00 : halts (TM_from_str "1RB1LE_1LC1RF_1LA1RD_1LE0LC_1LG0LB_0RB0RC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21071268). vm_cast_no_check (eq_refl (Some true)). Qed.
