(* BSIM7_005.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=901831077 ops=212640 p=12 *)
Lemma bsim_005_00 : ~ halts (TM_from_str "1RB1RA_1LC0RA_1LD0LD_1RC1LE_0LF0LC_1RA1LG_0RF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 212656). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=10470748967 ops=240714 p=12 *)
Lemma bsim_005_01 : halts (TM_from_str "1RB0RG_1RC0RB_0RD0LC_1LE0LF_1LF---_1RA0LC_0LD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 240730). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10470748966 ops=240714 p=12 *)
Lemma bsim_005_02 : halts (TM_from_str "1RB0RG_1RC0RB_0RD0LC_1LE0LF_1LF---_1RA0LC_0RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 240730). vm_cast_no_check (eq_refl (Some true)). Qed.
