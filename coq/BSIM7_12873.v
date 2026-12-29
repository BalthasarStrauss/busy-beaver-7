(* BSIM7_12873.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12873) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=126595275931813 ops=32735312 p=10 *)
Lemma bsim_12873_00 : halts (TM_from_str "1RB1LG_1RC0RD_1LD0LA_0LF1LE_1RB1LC_0RE---_0LB0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32735328). vm_cast_no_check (eq_refl (Some true)). Qed.
