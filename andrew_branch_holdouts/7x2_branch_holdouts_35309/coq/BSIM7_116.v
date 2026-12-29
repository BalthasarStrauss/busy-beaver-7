(* BSIM7_116.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 116) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11702086743 ops=447534 p=12 *)
Lemma bsim_116_00 : halts (TM_from_str "1RB1LD_1RC1RE_1LA0LC_---0LC_0RF0RC_1RG0RD_1RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447550). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702086743 ops=447534 p=12 *)
Lemma bsim_116_01 : halts (TM_from_str "1RB1RD_1RC1RE_1LD0LC_1RB1LC_0RF0RC_1RA0RG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447550). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702459903 ops=447534 p=12 *)
Lemma bsim_116_02 : halts (TM_from_str "1RB1RD_1RC1RE_1LD0LC_1RB1LC_0RF0RC_1RA1RG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447550). vm_cast_no_check (eq_refl (Some true)). Qed.
