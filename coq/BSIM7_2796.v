(* BSIM7_2796.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2796) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30325542495045 ops=35073438 p=12 *)
Lemma bsim_2796_00 : halts (TM_from_str "1RB0LE_1RC0LA_1RD0RB_1LA0LC_---1RF_1LG1LB_1RG1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35073454). vm_cast_no_check (eq_refl (Some true)). Qed.
