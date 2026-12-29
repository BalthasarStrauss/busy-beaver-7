(* BSIM7_2772.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2772) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16677360200 ops=22945685 p=12 *)
Lemma bsim_2772_00 : halts (TM_from_str "1RB1LA_1RC0RG_1RD1RB_1RE---_1LF0LA_1RD1LE_1LE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22945701). vm_cast_no_check (eq_refl (Some true)). Qed.
