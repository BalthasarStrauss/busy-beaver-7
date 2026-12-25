(* BSIM7_350.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 350) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1303129965946 ops=30883206 p=8 *)
Lemma bsim_350_00 : halts (TM_from_str "1RB1LF_0RC1RD_1LA0LD_1LC1LE_0LB0RE_0LA0LG_1LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30883222). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29839418420856 ops=32827595 p=8 *)
Lemma bsim_350_01 : halts (TM_from_str "1RB0RG_0LC1LD_0RA1LD_1LB1RE_1LB0RF_0RA0RD_---1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32827611). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=320353926993 ops=43580797 p=12 *)
Lemma bsim_350_02 : halts (TM_from_str "1RB1LG_0LC0RB_0LE0RD_1RC1LD_1RA0LF_1RG---_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43580813). vm_cast_no_check (eq_refl (Some true)). Qed.
