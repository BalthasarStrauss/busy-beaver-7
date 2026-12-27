(* BSIM7_3870.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3870) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105072417009335 ops=32737249 p=12 *)
Lemma bsim_3870_00 : halts (TM_from_str "1RB0LE_1RC1RB_0LD0RB_0LG1LA_0RE1LF_1LC0LE_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32737265). vm_cast_no_check (eq_refl (Some true)). Qed.
