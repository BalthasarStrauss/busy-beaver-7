(* BSIM7_969.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 969) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21631484332492 ops=27081357 p=10 *)
Lemma bsim_969_00 : halts (TM_from_str "1RB0RA_1LC1RA_1LF0LD_0RE0LA_0LB---_0LG1LD_1RE0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27081373). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301687060362 ops=27083432 p=12 *)
Lemma bsim_969_01 : halts (TM_from_str "1RB0LE_0RC0LC_1RD0RF_1LE0RG_1RB0LD_1RA1LB_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301591525468 ops=27083432 p=12 *)
Lemma bsim_969_02 : halts (TM_from_str "1RB0LE_0RC0LC_1RD0RF_1LE1RG_1LA0LE_1RA0RF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.
