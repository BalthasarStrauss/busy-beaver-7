(* BSIM7_735.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 735) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69211353580 ops=26695312 p=12 *)
Lemma bsim_735_00 : halts (TM_from_str "1RB1RE_0LC1RG_1LF0LD_1LE1RC_0RA1LD_---0LA_1RF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26695328). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=37410539157 ops=26889271 p=6 *)
Lemma bsim_735_01 : halts (TM_from_str "1RB0LG_1RC0RA_1LD0LF_0RE0LD_0LC1RF_0RB1RA_1RD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26889287). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=72085805852384 ops=26987862 p=12 *)
Lemma bsim_735_02 : halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_0LB1LG_1RB0RF_0RC0RF_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26987878). vm_cast_no_check (eq_refl (Some true)). Qed.
