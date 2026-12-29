(* BSIM7_13314.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13314) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16207365869654 ops=22263541 p=12 *)
Lemma bsim_13314_00 : halts (TM_from_str "1RB1RF_1RC0RB_1LD0RA_0LB0LE_0LF0LE_1RG1LD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22263557). vm_cast_no_check (eq_refl (Some true)). Qed.
