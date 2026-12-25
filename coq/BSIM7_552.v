(* BSIM7_552.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 552) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156215433291 ops=35173654 p=12 *)
Lemma bsim_552_00 : halts (TM_from_str "1RB1RD_0RC0LG_1LD0RG_1LE1LC_1LF0LC_1RD---_1LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35173670). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=156182858057 ops=35173654 p=12 *)
Lemma bsim_552_01 : halts (TM_from_str "1RB1RD_0RC1RB_1LD0RG_1LE1LC_1LF0LC_1RD---_1LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35173670). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=190558546926 ops=35556232 p=12 *)
Lemma bsim_552_02 : halts (TM_from_str "1RB1LC_0RC0RG_1LD0LA_1RE1RB_---1RF_1LA1LF_0LF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35556248). vm_cast_no_check (eq_refl (Some true)). Qed.
