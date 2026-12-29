(* BSIM7_182.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 182) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15564706933 ops=485036 p=12 *)
Lemma bsim_182_00 : halts (TM_from_str "1RB0LA_1RC1LD_0LD0LE_1RE1LA_1LA0RF_1RD0RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485052). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15564706931 ops=485036 p=12 *)
Lemma bsim_182_01 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_1RE1LA_0LA0LB_1RA0RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485052). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12454556429 ops=485049 p=12 *)
Lemma bsim_182_02 : halts (TM_from_str "1RB0LC_0LC1RC_0RD1LD_0LE0RB_1LF0LF_1LA0RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485065). vm_cast_no_check (eq_refl (Some true)). Qed.
