(* BSIM7_3117.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3117) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40500697602917 ops=37470059 p=12 *)
Lemma bsim_3117_00 : halts (TM_from_str "1RB1RF_1LC0RD_0LD1LB_1RE0LB_0RA1LF_1RC1RG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37470075). vm_cast_no_check (eq_refl (Some true)). Qed.
