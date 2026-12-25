(* BSIM7_460.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 460) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=607790091875769 ops=79672694 p=12 *)
Lemma bsim_460_00 : halts (TM_from_str "1RB0RD_1LC0RA_0RD0LB_1RA1RE_0LE0LF_1LG---_0LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 79672710). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=386895813063271 ops=87608652 p=12 *)
Lemma bsim_460_01 : halts (TM_from_str "1RB0LE_0RC1RG_1RD1LD_0LE0LD_1RG1RF_1LD---_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 87608668). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=543417067695 ops=88112801 p=12 *)
Lemma bsim_460_02 : halts (TM_from_str "1RB0LF_0LC1RA_1RE1LD_1LC1LD_0RG0LF_1LB1LA_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 88112817). vm_cast_no_check (eq_refl (Some true)). Qed.
