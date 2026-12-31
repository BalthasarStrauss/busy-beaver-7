(* BSIM7_18891.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18891) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53670287256987 ops=21060357 p=8 *)
Lemma bsim_18891_00 : halts (TM_from_str "1RB0RD_0RC1LF_0RD1RF_1RE0LB_1LB1RG_1LD1RD_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21060373). vm_cast_no_check (eq_refl (Some true)). Qed.
