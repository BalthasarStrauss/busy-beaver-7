(* BSIM7_16399.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16399) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8158698609146 ops=21631674 p=8 *)
Lemma bsim_16399_00 : halts (TM_from_str "1RB1LE_0LB0RC_1RD1LA_1LA1RF_0LA1RG_1RG0RD_---1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21631690). vm_cast_no_check (eq_refl (Some true)). Qed.
