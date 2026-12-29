(* BSIM7_608.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 608) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153908121145 ops=1486251 p=12 *)
Lemma bsim_608_00 : halts (TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_1RF1RG_0LB0LC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486267). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153907000067 ops=1486251 p=12 *)
Lemma bsim_608_01 : halts (TM_from_str "1RB1RD_1RC1LG_1LD0RA_1RE0LD_0RF1RG_0LC1RB_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486267). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153908121141 ops=1486251 p=12 *)
Lemma bsim_608_02 : halts (TM_from_str "1RB1RD_1RC1LG_1LD0RA_1RE0LD_1RF1RG_0LB0LC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486267). vm_cast_no_check (eq_refl (Some true)). Qed.
