(* BSIM7_157.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 157) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=334326034376860 ops=47072789 p=12 *)
Lemma bsim_157_00 : halts (TM_from_str "1RB---_1RC0LC_0LD0RE_1LB1RD_0RD1LF_1LE0LG_0LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47072805). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=425434902994891 ops=64852784 p=12 *)
Lemma bsim_157_01 : halts (TM_from_str "1RB0LD_1LC0LG_1RF1RD_0LA0RE_1RF---_1LG1RG_0RC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 64852800). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=659493094646350 ops=83780644 p=9 *)
Lemma bsim_157_02 : halts (TM_from_str "1RB0RE_1LC1RG_1RA1LD_1LE0LD_1RF1LC_0RD0RA_---1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 83780660). vm_cast_no_check (eq_refl (Some true)). Qed.
