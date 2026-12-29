(* BSIM7_12720.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12720) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115485809958730 ops=33463641 p=12 *)
Lemma bsim_12720_00 : halts (TM_from_str "1RB1LE_1RC0LG_0LD1LC_1RE1LA_1RF1LF_1LB0RF_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33463657). vm_cast_no_check (eq_refl (Some true)). Qed.
