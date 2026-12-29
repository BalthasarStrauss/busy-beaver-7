(* BSIM7_607.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 607) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153907000071 ops=1486251 p=12 *)
Lemma bsim_607_00 : halts (TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_0RF1RG_0LC1RB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486267). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153908121141 ops=1486251 p=12 *)
Lemma bsim_607_01 : halts (TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_1RF1RG_0LB0LC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486267). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153908121143 ops=1486251 p=12 *)
Lemma bsim_607_02 : halts (TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_1RF1RG_0LB0LC_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486267). vm_cast_no_check (eq_refl (Some true)). Qed.
