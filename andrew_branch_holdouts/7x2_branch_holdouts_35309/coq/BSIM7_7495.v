(* BSIM7_7495.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7495) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2251370669250 ops=359065052 p=6 *)
Lemma bsim_7495_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_0LE0LG_1LA0LF_1LE0LC_1LB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 359065068). vm_cast_no_check (eq_refl (Some true)). Qed.
