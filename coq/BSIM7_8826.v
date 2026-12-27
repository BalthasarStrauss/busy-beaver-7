(* BSIM7_8826.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8826) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74878373010240 ops=40701527 p=7 *)
Lemma bsim_8826_00 : halts (TM_from_str "1RB1LC_1LA0RG_1LD0RC_1LE---_0LF1RB_0LG0RF_1LA0RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40701543). vm_cast_no_check (eq_refl (Some true)). Qed.
