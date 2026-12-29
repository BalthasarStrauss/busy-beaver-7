(* BSIM7_14513.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14513) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55472179837 ops=22525855 p=12 *)
Lemma bsim_14513_00 : halts (TM_from_str "1RB1LG_1RC1RF_0LD0RB_---1LE_1LA0LB_0LC0RE_0RD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525871). vm_cast_no_check (eq_refl (Some true)). Qed.
