(* BSIM7_730.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 730) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77091737431806 ops=24177174 p=12 *)
Lemma bsim_730_00 : halts (TM_from_str "1RB---_1LC1RG_0LD0LC_1LE1RB_1RF1LF_0LG0RF_0RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24177190). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32773423089796 ops=24255478 p=9 *)
Lemma bsim_730_01 : halts (TM_from_str "1RB0LG_1RC0RF_1LD1LC_1LE0LC_1LA0RD_0RB1RF_---0LF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24255494). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=34223498531645 ops=24478999 p=12 *)
Lemma bsim_730_02 : halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_0RA1RG_1RA0LF_1RB1RD_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24479015). vm_cast_no_check (eq_refl (Some true)). Qed.
