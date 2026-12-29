(* BSIM7_4345.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4345) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83746929973 ops=48019554 p=12 *)
Lemma bsim_4345_00 : halts (TM_from_str "1RB1RF_1LC1RG_1RE0RD_---1LB_0LD1RF_1RA1LG_0RE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019570). vm_cast_no_check (eq_refl (Some true)). Qed.
