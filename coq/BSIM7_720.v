(* BSIM7_720.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 720) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63184924315818 ops=20383127 p=7 *)
Lemma bsim_720_00 : halts (TM_from_str "1RB0LD_1RC1RE_1LA0RE_0LG0LC_0RF0RG_0RB---_1RB0LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20383143). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=63184924315818 ops=20383127 p=7 *)
Lemma bsim_720_01 : halts (TM_from_str "1RB0LE_1RC1RF_1LD0RF_1RB0LE_0LA0LC_0RG0RA_0RB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20383143). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=88032307058569 ops=20420005 p=12 *)
Lemma bsim_720_02 : halts (TM_from_str "1RB1LD_1RC0LE_1LA1RG_1RE0LD_0LA1RF_0RA0RD_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20420021). vm_cast_no_check (eq_refl (Some true)). Qed.
