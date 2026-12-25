(* BSIM7_662.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 662) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80594135958936 ops=31686166 p=12 *)
Lemma bsim_662_00 : halts (TM_from_str "1RB---_1LC1RA_1RE1LD_0LB1LE_1LG0RF_1RC0RF_0LD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31686182). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=209273436023969 ops=31911613 p=12 *)
Lemma bsim_662_01 : halts (TM_from_str "1RB---_0RC0RG_1LD1RE_0LC1RD_1LF0RG_1RA0LF_1RF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31911629). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=77780502229543 ops=31917017 p=12 *)
Lemma bsim_662_02 : halts (TM_from_str "1RB0RA_0RC0LC_1LD1RG_1LE0LF_---1RD_1LB0LG_1RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31917033). vm_cast_no_check (eq_refl (Some true)). Qed.
