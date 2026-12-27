(* BSIM7_10671.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10671) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=222252691176005 ops=38581758 p=12 *)
Lemma bsim_10671_00 : halts (TM_from_str "1RB1LE_1RC1LF_1RD---_0LE0RG_1LC0LB_0LB1LF_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38581774). vm_cast_no_check (eq_refl (Some true)). Qed.
