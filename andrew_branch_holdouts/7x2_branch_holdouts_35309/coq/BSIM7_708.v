(* BSIM7_708.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 708) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902675923 ops=1507563 p=12 *)
Lemma bsim_708_00 : halts (TM_from_str "1RB1LA_1LA0LC_1LG1LD_1RE1LB_---0RF_0RC0RF_0RD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902195447 ops=1507563 p=12 *)
Lemma bsim_708_01 : halts (TM_from_str "1RB1LA_1LA0LC_1LG1LD_1RE1LB_---0RF_0RC0RF_1LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902675923 ops=1507563 p=12 *)
Lemma bsim_708_02 : halts (TM_from_str "1RB1LA_1LA0LC_1LG1LD_1RE1LB_---0RF_0RC0RF_1RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
