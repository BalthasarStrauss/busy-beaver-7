(* BSIM7_710.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 710) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77209219974395 ops=35273698 p=12 *)
Lemma bsim_710_00 : halts (TM_from_str "1RB1LF_0RC---_0LD1RD_1RE1LA_1RF0RG_1LC0LA_1RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35273714). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83405219614105 ops=35323819 p=8 *)
Lemma bsim_710_01 : halts (TM_from_str "1RB1LC_1LA1LD_0LB---_1LE0LE_1RF0LB_0RG0RF_1LB1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35323835). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=76405552668111 ops=35486292 p=10 *)
Lemma bsim_710_02 : halts (TM_from_str "1RB---_1RC1LF_0RD1RB_1RE0RB_1LF1RA_1LG0LF_1RG1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35486308). vm_cast_no_check (eq_refl (Some true)). Qed.
