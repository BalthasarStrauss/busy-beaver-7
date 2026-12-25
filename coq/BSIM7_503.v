(* BSIM7_503.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 503) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26221821373 ops=22207791 p=12 *)
Lemma bsim_503_00 : halts (TM_from_str "1RB0LB_1LC0RA_---0RD_0LF1RE_1RD0LG_1RD1LF_1LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22207807). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26139731265 ops=22286369 p=12 *)
Lemma bsim_503_01 : halts (TM_from_str "1RB0LE_1LC1RD_1LA1LC_1RG0LE_1RF1LA_1RB1RE_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22286385). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=52247753045 ops=22292969 p=12 *)
Lemma bsim_503_02 : halts (TM_from_str "1RB1RF_1LC1RE_0LD1LC_1RA1LA_0RG0LD_0LG1LE_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22292985). vm_cast_no_check (eq_refl (Some true)). Qed.
