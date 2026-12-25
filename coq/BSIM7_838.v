(* BSIM7_838.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 838) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27171765310384 ops=44285578 p=8 *)
Lemma bsim_838_00 : halts (TM_from_str "1RB0RA_1LC1RA_---1LD_1LE1RG_0LF1LG_1LA0LD_0LC1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44285594). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153453951903448 ops=44370171 p=9 *)
Lemma bsim_838_01 : halts (TM_from_str "1RB1RG_0RC0LC_1LD0LE_1LE0RB_1RF0RB_0RA0LF_1RC---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 44370187). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=432824524677034 ops=44542685 p=12 *)
Lemma bsim_838_02 : halts (TM_from_str "1RB0RB_1LC0RE_0RF0LD_1RE1LG_1RA1RB_---1RG_1LD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44542701). vm_cast_no_check (eq_refl (Some true)). Qed.
