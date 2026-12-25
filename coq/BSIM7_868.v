(* BSIM7_868.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 868) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12330508251243 ops=22945216 p=12 *)
Lemma bsim_868_00 : halts (TM_from_str "1RB0LC_1LA0LD_1RD---_1LB1LE_1RF1LD_1LE0RG_0LE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22945232). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13861721354358 ops=23550856 p=11 *)
Lemma bsim_868_01 : halts (TM_from_str "1RB1RF_0RC0RD_1LD0RG_1LE1LA_1RA0LE_1RE0RA_---1RB") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 23550872). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42441806557 ops=23564906 p=12 *)
Lemma bsim_868_02 : halts (TM_from_str "1RB1LC_1LA1RF_1LD0RB_1LE1LB_1LB0LE_---0RG_1RC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23564922). vm_cast_no_check (eq_refl (Some true)). Qed.
