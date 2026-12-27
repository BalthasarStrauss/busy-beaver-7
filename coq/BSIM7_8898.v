(* BSIM7_8898.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8898) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35483786757 ops=40972477 p=12 *)
Lemma bsim_8898_00 : halts (TM_from_str "1RB0RD_0LC1RD_1RE1LA_0RE0LB_1LB1RF_0RB0RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40972493). vm_cast_no_check (eq_refl (Some true)). Qed.
