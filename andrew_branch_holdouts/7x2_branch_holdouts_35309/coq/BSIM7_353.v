(* BSIM7_353.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 353) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29465419634 ops=676905 p=12 *)
Lemma bsim_353_00 : halts (TM_from_str "1RB1RF_0RC0LC_1LD1RE_1RE0LF_1LB0RE_1RE0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 676921). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46485109754 ops=677099 p=7 *)
Lemma bsim_353_01 : halts (TM_from_str "1RB1LG_1LC1RD_---0LD_1LE0LD_0LF1LA_1RA0RF_0LB1RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 677115). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10149345323 ops=678491 p=6 *)
Lemma bsim_353_02 : halts (TM_from_str "1RB0LD_0LC0RB_1RA1LC_0LG1LE_1LF0RG_1LB0LD_---0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 678507). vm_cast_no_check (eq_refl (Some true)). Qed.
