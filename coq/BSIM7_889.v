(* BSIM7_889.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 889) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31631921093571 ops=32111641 p=12 *)
Lemma bsim_889_00 : halts (TM_from_str "1RB0LE_0RC0RG_1RD0RC_1LA1RB_1LF1LF_0LF0LA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32111657). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=56044837448 ops=32412975 p=12 *)
Lemma bsim_889_01 : halts (TM_from_str "1RB1RF_1LC0RC_0LE0LD_1RA1LD_1RC1RB_1RG0RB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32412991). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=74726442016 ops=32425220 p=12 *)
Lemma bsim_889_02 : halts (TM_from_str "1RB0LD_1LC1RB_1RF1LD_1LE1LG_1RF0RC_---0RB_0LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32425236). vm_cast_no_check (eq_refl (Some true)). Qed.
