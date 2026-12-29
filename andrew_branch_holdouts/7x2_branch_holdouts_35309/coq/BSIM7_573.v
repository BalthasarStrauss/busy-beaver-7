(* BSIM7_573.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 573) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76460378467 ops=1203542 p=12 *)
Lemma bsim_573_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1LA_0LE0LG_1RF1LE_1LE0LC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1203558). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=110196772246 ops=1208255 p=8 *)
Lemma bsim_573_01 : halts (TM_from_str "1RB1LG_1RC0RD_1RD0LC_0RE0LD_1LE1RF_0RG0RA_1LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 1208271). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17938711352 ops=1210996 p=9 *)
Lemma bsim_573_02 : halts (TM_from_str "1RB0RF_1LC1RA_0LE1LD_1LC0LB_1LF0LG_1RA0RF_0LD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 1211012). vm_cast_no_check (eq_refl (Some true)). Qed.
