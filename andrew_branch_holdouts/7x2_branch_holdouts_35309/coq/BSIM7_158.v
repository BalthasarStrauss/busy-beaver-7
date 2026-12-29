(* BSIM7_158.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 158) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12387212310 ops=478254 p=12 *)
Lemma bsim_158_00 : halts (TM_from_str "1RB---_1LC0RA_1LD1LB_1LE0RE_1RF0LC_0RF1RG_0RB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 478270). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387212310 ops=478254 p=12 *)
Lemma bsim_158_01 : halts (TM_from_str "1RB---_1LC1RA_1LD1LB_1LE0RE_1RF0LC_0RF1RG_0RB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 478270). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387212312 ops=478255 p=12 *)
Lemma bsim_158_02 : halts (TM_from_str "1RB---_1LC1LA_1LD1LB_1LE0RE_1RF0LC_0RF1RG_0RB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 478271). vm_cast_no_check (eq_refl (Some true)). Qed.
