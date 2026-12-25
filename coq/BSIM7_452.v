(* BSIM7_452.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 452) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51634150876 ops=38797591 p=12 *)
Lemma bsim_452_00 : halts (TM_from_str "1RB0LG_0RC---_1RD0LA_0RE1LA_1RF0RA_0RG1LC_1LE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38797607). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=135220359983 ops=39175715 p=12 *)
Lemma bsim_452_01 : halts (TM_from_str "1RB0LE_1LC1RA_0LD1LC_1RA1LB_1LF1LA_0RG1RE_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39175731). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32789934972 ops=41538932 p=4 *)
Lemma bsim_452_02 : halts (TM_from_str "1RB---_1LC0RA_1LD0LB_0RD1RE_1LG0RF_0RC1RF_0RC0LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 41538948). vm_cast_no_check (eq_refl (Some true)). Qed.
