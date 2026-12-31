(* BSIM7_17544.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17544) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184531479396 ops=21561513 p=12 *)
Lemma bsim_17544_00 : halts (TM_from_str "1RB1RG_1RC0RA_1LD0RB_1RF0LE_1LD0LF_0LB0RB_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21561529). vm_cast_no_check (eq_refl (Some true)). Qed.
