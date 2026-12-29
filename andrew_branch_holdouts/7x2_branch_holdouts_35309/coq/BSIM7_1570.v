(* BSIM7_1570.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1570) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=159949786128 ops=3101151 p=7 *)
Lemma bsim_1570_00 : halts (TM_from_str "1RB1RG_1RC0LB_1LD1RE_---1LB_0RG1RF_1LC0RA_0RA0RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 3101167). vm_cast_no_check (eq_refl (Some true)). Qed.
