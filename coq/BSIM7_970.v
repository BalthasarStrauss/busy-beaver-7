(* BSIM7_970.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 970) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26656195393957 ops=27139717 p=12 *)
Lemma bsim_970_00 : halts (TM_from_str "1RB0RA_1LC0RC_0LG0LD_1RE0LB_0LF---_1RA0RE_0RF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27139733). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=72247356095 ops=27323292 p=12 *)
Lemma bsim_970_01 : halts (TM_from_str "1RB1RE_1LC0RF_1LD1LD_1RA0LB_---1RD_0RG1RC_1LG0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27323308). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26759047106004 ops=27971505 p=10 *)
Lemma bsim_970_02 : halts (TM_from_str "1RB0RF_1LC0LC_1RE1LD_1LB1LG_---0RA_0RA1RF_0LA1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27971521). vm_cast_no_check (eq_refl (Some true)). Qed.
