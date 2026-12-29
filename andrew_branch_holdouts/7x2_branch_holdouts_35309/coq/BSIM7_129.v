(* BSIM7_129.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 129) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16755325247 ops=453774 p=12 *)
Lemma bsim_129_00 : halts (TM_from_str "1RB1LE_0RC0RB_1RD1LA_1LE---_1RF0LE_1RG1LF_0RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 453790). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=21704543251 ops=458865 p=9 *)
Lemma bsim_129_01 : halts (TM_from_str "1RB0LA_1RC0RG_1LD0RE_0RB1LA_---1RF_1RG0LC_1RA0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 458881). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11165979940 ops=460086 p=12 *)
Lemma bsim_129_02 : halts (TM_from_str "1RB1LA_1LC1RE_1RF0LD_1LA---_0RB0RE_0LG1LF_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 460102). vm_cast_no_check (eq_refl (Some true)). Qed.
