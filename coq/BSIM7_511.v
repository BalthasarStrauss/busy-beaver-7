(* BSIM7_511.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 511) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71702420621 ops=23436640 p=12 *)
Lemma bsim_511_00 : halts (TM_from_str "1RB1RA_0LC0RD_1LG1LD_1LE0LF_1LA0RC_0RA1LC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23436656). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=71702432301 ops=23436640 p=12 *)
Lemma bsim_511_01 : halts (TM_from_str "1RB1RA_0LC0RD_1LG1LD_1LE0LF_1LA0RC_0RA1LC_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23436656). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42800159208 ops=23437496 p=12 *)
Lemma bsim_511_02 : halts (TM_from_str "1RB0LF_0LC0LA_1RD1LB_1LE0RA_1RF1LD_0RC0LG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23437512). vm_cast_no_check (eq_refl (Some true)). Qed.
