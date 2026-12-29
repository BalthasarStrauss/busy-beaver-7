(* BSIM7_606.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153903796923 ops=1486233 p=12 *)
Lemma bsim_606_00 : halts (TM_from_str "1RB1LE_1LC0RD_---1LD_1RA1RE_1RF0LE_1RG1RC_0LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486249). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153907000067 ops=1486251 p=12 *)
Lemma bsim_606_01 : halts (TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_0RF1RG_0LC1RB_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486267). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153907000069 ops=1486251 p=12 *)
Lemma bsim_606_02 : halts (TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_0RF1RG_0LC1RB_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486267). vm_cast_no_check (eq_refl (Some true)). Qed.
