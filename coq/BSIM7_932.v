(* BSIM7_932.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 932) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301725273844 ops=27083432 p=12 *)
Lemma bsim_932_00 : halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0RF_1RA0RD_0LG---_1RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26656108752880 ops=27139717 p=12 *)
Lemma bsim_932_01 : halts (TM_from_str "1RB0RA_1LC0RC_0LE0LD_1RA0LF_0RD1LG_1LC0RC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27139733). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=41319074917 ops=27251809 p=12 *)
Lemma bsim_932_02 : halts (TM_from_str "1RB0RD_1RC0RE_1RD1RG_0RE1RE_1LE0LF_1RA1LF_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27251825). vm_cast_no_check (eq_refl (Some true)). Qed.
