(* BSIM7_7979.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112275843064403 ops=20306528 p=12 *)
Lemma bsim_7979_00 : halts (TM_from_str "1RB1RD_1LC0RD_1RD0LC_1RE---_1RF0LA_0RG1RB_0LB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
