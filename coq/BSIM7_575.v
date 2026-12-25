(* BSIM7_575.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 575) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203326192588 ops=49102266 p=12 *)
Lemma bsim_575_00 : halts (TM_from_str "1RB1RF_0RC0RA_1LD1LG_0LE1LF_1LA1LE_1RA0LD_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49102282). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184760556321 ops=49643890 p=12 *)
Lemma bsim_575_01 : halts (TM_from_str "1RB1RE_0LC0RA_---1LD_1LE1LC_0LF0LG_1RF1RG_1RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49643906). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=131953391884 ops=49698720 p=12 *)
Lemma bsim_575_02 : halts (TM_from_str "1RB1LG_1RC0RA_1LD0RF_---1LE_0LA0LB_0RA1RD_0RD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49698736). vm_cast_no_check (eq_refl (Some true)). Qed.
