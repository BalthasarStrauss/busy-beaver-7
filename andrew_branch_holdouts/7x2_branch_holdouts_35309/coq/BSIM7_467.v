(* BSIM7_467.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 467) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51528451055 ops=854460 p=12 *)
Lemma bsim_467_00 : halts (TM_from_str "1RB0RE_0LC1RF_---1RD_1LE0LD_1RA0LD_0RD0RG_0RF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 854476). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51528143627 ops=854460 p=12 *)
Lemma bsim_467_01 : halts (TM_from_str "1RB0RE_1LC1RF_---0LD_1LE0LD_1RA0LD_0RD0RG_0RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 854476). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51528143628 ops=854460 p=12 *)
Lemma bsim_467_02 : halts (TM_from_str "1RB0RE_1LC1RF_---0LD_1LE0LD_1RA0LD_0RD0RG_0RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 854476). vm_cast_no_check (eq_refl (Some true)). Qed.
