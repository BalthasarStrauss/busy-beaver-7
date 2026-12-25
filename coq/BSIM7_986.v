(* BSIM7_986.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 986) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19079659856217 ops=32650186 p=12 *)
Lemma bsim_986_00 : halts (TM_from_str "1RB0RA_1LC1RA_1LE1LD_1LC0LD_1RF1LD_0RA1RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32650202). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=25538618124694 ops=33065193 p=12 *)
Lemma bsim_986_01 : halts (TM_from_str "1RB1LF_1RC1RA_1LD1RF_1LE1LD_0LA0LC_1LF0RG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31923322239536 ops=33065193 p=12 *)
Lemma bsim_986_02 : halts (TM_from_str "1RB1LG_1RC1RA_1LD0RA_---1LE_1LF1LE_0LA0LC_1RB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
