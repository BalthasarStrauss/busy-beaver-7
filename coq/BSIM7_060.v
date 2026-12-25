(* BSIM7_060.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 60) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=164012449353417 ops=56017967 p=12 *)
Lemma bsim_060_00 : halts (TM_from_str "1RB0RG_0RC1RB_1LD0RD_0LE1LE_0RA1LF_0LD0LF_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56017983). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=169160504291500 ops=56327009 p=10 *)
Lemma bsim_060_01 : halts (TM_from_str "1RB1RC_1RC0RG_1RD0LC_1LE0RE_0LF1LC_0RA0RE_---1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 56327025). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=194727336333 ops=56381870 p=12 *)
Lemma bsim_060_02 : halts (TM_from_str "1RB1LG_1LC1LD_1LA0LB_---1RE_0RF1RE_1RB1RG_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56381886). vm_cast_no_check (eq_refl (Some true)). Qed.
