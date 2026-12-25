(* BSIM7_447.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 447) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199798163644 ops=51619482 p=12 *)
Lemma bsim_447_00 : halts (TM_from_str "1RB1LA_1RC0RE_1RD0LD_1RE1RD_1LF0RG_---0RE_1LG0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51619498). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=97355430069 ops=65282380 p=12 *)
Lemma bsim_447_01 : halts (TM_from_str "1RB1LE_1LC1RF_1RD0RC_1LA0RC_0LF---_0LG1LG_0LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65282396). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=221873939515 ops=77759960 p=12 *)
Lemma bsim_447_02 : halts (TM_from_str "1RB1LE_0RC1RF_1LD0LE_0RE0RA_1LC1RD_1RD1RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 77759976). vm_cast_no_check (eq_refl (Some true)). Qed.
