(* BSIM7_069.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 69) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=172082709795377 ops=65717413 p=12 *)
Lemma bsim_069_00 : halts (TM_from_str "1RB0RD_0RC0LF_1LD1RA_1RD1LE_1RF0LE_0LD0RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65717429). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=116756926200 ops=65961549 p=12 *)
Lemma bsim_069_01 : halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_0RE---_1LG1RF_0RA1LF_0RG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65961565). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=136216605024 ops=65963005 p=12 *)
Lemma bsim_069_02 : halts (TM_from_str "1RB1RE_1LC1RG_0RD1RD_0RA1LD_0LF1LF_1LA0LF_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65963021). vm_cast_no_check (eq_refl (Some true)). Qed.
