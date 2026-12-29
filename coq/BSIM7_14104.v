(* BSIM7_14104.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14104) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48112808782227 ops=23732675 p=7 *)
Lemma bsim_14104_00 : halts (TM_from_str "1RB1LC_1RC0RF_0LD0RB_---1LE_1LB1LA_0LG1LF_1RB1RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23732691). vm_cast_no_check (eq_refl (Some true)). Qed.
