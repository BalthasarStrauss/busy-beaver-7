(* BSIM7_756.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 756) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108331746269588 ops=37140656 p=12 *)
Lemma bsim_756_00 : halts (TM_from_str "1RB1RB_1LC0RB_1LF0LD_1LE1LB_0LC1RA_1RA0LG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37140672). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14896383404400 ops=37192203 p=10 *)
Lemma bsim_756_01 : halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_0LC0LD_1LD---_1RG1RA_1LC1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37192219). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=135635933105053 ops=37198208 p=7 *)
Lemma bsim_756_02 : halts (TM_from_str "1RB1RC_1LC0LB_1RD1LB_0RF0RE_0RG0RA_1RB---_0LF1LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 37198224). vm_cast_no_check (eq_refl (Some true)). Qed.
