(* BSIM7_976.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 976) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27441786119025 ops=29850333 p=12 *)
Lemma bsim_976_00 : halts (TM_from_str "1RB0RE_0RC1RF_1RD1LC_1LE0RG_1LA1LD_---1RB_1RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29850349). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=3277748469412 ops=29865552 p=8 *)
Lemma bsim_976_01 : halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0LA0LC_1LF---_1RG0RF_0RB1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29865568). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13244465333783 ops=30024661 p=8 *)
Lemma bsim_976_02 : halts (TM_from_str "1RB1RE_1RC1RD_1LD0LC_0RB1LA_---0RF_1RA0RG_1LG0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30024677). vm_cast_no_check (eq_refl (Some true)). Qed.
