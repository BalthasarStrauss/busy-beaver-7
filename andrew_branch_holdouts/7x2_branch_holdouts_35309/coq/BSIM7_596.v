(* BSIM7_596.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 596) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128481226745 ops=1377405 p=12 *)
Lemma bsim_596_00 : halts (TM_from_str "1RB1RE_0RC0RG_1LD0LA_0RA1LB_1LF1RB_0LA0LF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1377421). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=128481226745 ops=1377405 p=12 *)
Lemma bsim_596_01 : halts (TM_from_str "1RB1RE_0RC0RG_1LD0LA_0RA1LC_1LF1RB_0LA0LF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1377421). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=102786912982 ops=1377414 p=12 *)
Lemma bsim_596_02 : halts (TM_from_str "1RB0LD_1LC1RE_0LD0LC_1RE1RB_0RA0RF_0RG---_0RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1377430). vm_cast_no_check (eq_refl (Some true)). Qed.
