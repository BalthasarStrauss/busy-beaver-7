(* BSIM7_067.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 67) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101038526048729 ops=62796627 p=12 *)
Lemma bsim_067_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RB1LE_0LD1LF_1LG---_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 62796643). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=328774509547752 ops=63631870 p=12 *)
Lemma bsim_067_01 : halts (TM_from_str "1RB1LE_1LC1RG_1RA0LD_0RC---_1RF0LE_0LA0RA_1LF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 63631886). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=206703827694531 ops=64304177 p=9 *)
Lemma bsim_067_02 : halts (TM_from_str "1RB0LG_1LC0RF_0LD0LB_0LE1LB_1LA0RA_0RA0RB_1RD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 64304193). vm_cast_no_check (eq_refl (Some true)). Qed.
