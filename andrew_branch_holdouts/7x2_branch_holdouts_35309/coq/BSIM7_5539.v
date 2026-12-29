(* BSIM7_5539.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5539) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148140629738 ops=88783828 p=9 *)
Lemma bsim_5539_00 : halts (TM_from_str "1RB1RC_0RC1LB_1LD0LB_1LE1RD_1RF1LA_---0RG_0RF0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783844). vm_cast_no_check (eq_refl (Some true)). Qed.
