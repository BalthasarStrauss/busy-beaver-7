(* BSIM7_459.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 459) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41268651194 ops=840745 p=12 *)
Lemma bsim_459_00 : halts (TM_from_str "1RB1RF_1RC1RF_1LD---_1RB1LE_1LD0LE_0RG0RE_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 840761). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=41268651228 ops=840752 p=12 *)
Lemma bsim_459_01 : halts (TM_from_str "1RB1RE_1LC---_1RA1LD_1LC0LD_0RF0RD_1RG0RD_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 840768). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=41268651228 ops=840752 p=12 *)
Lemma bsim_459_02 : halts (TM_from_str "1RB1RE_1LC---_1RA1LD_1LC0LD_0RF0RD_1RG0RD_1RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 840768). vm_cast_no_check (eq_refl (Some true)). Qed.
