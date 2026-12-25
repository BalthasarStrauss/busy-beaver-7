(* BSIM7_215.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 215) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83395309625 ops=45673319 p=12 *)
Lemma bsim_215_00 : halts (TM_from_str "1RB1RD_0LC0LG_1LD1LB_1LE0RA_1RF1LD_0LE1RF_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45673335). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108306415125 ops=51779386 p=12 *)
Lemma bsim_215_01 : halts (TM_from_str "1RB1LD_1LC1LD_0RE0LD_0LB1RG_1RB1RF_1RE0RD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51779402). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=318130895476659 ops=67596859 p=12 *)
Lemma bsim_215_02 : halts (TM_from_str "1RB0LF_1LC1RG_0RE0LD_1LE1LD_1RA1RF_1LC1RC_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 67596875). vm_cast_no_check (eq_refl (Some true)). Qed.
