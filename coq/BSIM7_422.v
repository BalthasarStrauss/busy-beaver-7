(* BSIM7_422.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 422) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=525357572633 ops=62277548 p=12 *)
Lemma bsim_422_00 : halts (TM_from_str "1RB0LB_1RC1LB_0LD0RG_---1LE_1LD1LF_1LG1RA_1RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 62277564). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=109436470084356 ops=65323004 p=12 *)
Lemma bsim_422_01 : halts (TM_from_str "1RB0LD_1RC1RE_0LD---_1LA1LD_0LG0RF_0LF1RG_0RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65323020). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=326888798318 ops=70380456 p=12 *)
Lemma bsim_422_02 : halts (TM_from_str "1RB1RF_1LC0LA_0RG0LD_1LE0LA_1RF1RC_0RB1RE_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70380472). vm_cast_no_check (eq_refl (Some true)). Qed.
