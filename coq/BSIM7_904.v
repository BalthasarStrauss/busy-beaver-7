(* BSIM7_904.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 904) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102467007828 ops=41907594 p=12 *)
Lemma bsim_904_00 : halts (TM_from_str "1RB1RE_1LC1LD_1RA0LD_1LB0RF_1RG1RA_1LD1LE_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41907610). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=57947210679461 ops=42126027 p=12 *)
Lemma bsim_904_01 : halts (TM_from_str "1RB1RF_1LC0LB_0LE0LD_1LB1RG_1RF0RA_1RC---_0RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42126043). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=133440297162652 ops=42253275 p=12 *)
Lemma bsim_904_02 : halts (TM_from_str "1RB1RG_0RC---_0LC1LD_0RE0LF_1LC1RA_1RE0LF_0RE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42253291). vm_cast_no_check (eq_refl (Some true)). Qed.
