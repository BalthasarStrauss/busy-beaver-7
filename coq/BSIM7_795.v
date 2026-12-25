(* BSIM7_795.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 795) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25576020481820 ops=22120668 p=12 *)
Lemma bsim_795_00 : halts (TM_from_str "1RB0RG_0RC1RA_1LD1RA_1LE0LD_1RF0RF_---0LC_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22120684). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14535460618862 ops=22135641 p=9 *)
Lemma bsim_795_01 : halts (TM_from_str "1RB1LF_1RC0LC_1LD1RE_1LB0LD_0RA0RD_1RF0RG_1LA---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135657). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=82752046241 ops=22379077 p=12 *)
Lemma bsim_795_02 : halts (TM_from_str "1RB1LB_1LA1LC_0LB0RD_1LG1RE_0RC1LF_---1RG_1RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379093). vm_cast_no_check (eq_refl (Some true)). Qed.
