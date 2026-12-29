(* BSIM7_457.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 457) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35373189587 ops=840741 p=12 *)
Lemma bsim_457_00 : halts (TM_from_str "1RB1RF_1RC1RD_0LD0LC_1RE1LC_1RF0RD_0RG---_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 840757). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=41268651222 ops=840745 p=12 *)
Lemma bsim_457_01 : halts (TM_from_str "1RB0LF_1RC1RF_1LD---_1RB1LE_1LD0LE_0RG0RE_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 840761). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=41268651222 ops=840745 p=12 *)
Lemma bsim_457_02 : halts (TM_from_str "1RB0LG_1RC1RF_1LD---_1RB1LE_1LD0LE_0RG0RE_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 840761). vm_cast_no_check (eq_refl (Some true)). Qed.
