(* BSIM7_1480.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1480) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=294128373223 ops=2672780 p=12 *)
Lemma bsim_1480_00 : halts (TM_from_str "1RB1LE_0LC1LB_1RD1LA_0RE0RD_0LF1RD_1LB0LG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2672796). vm_cast_no_check (eq_refl (Some true)). Qed.
