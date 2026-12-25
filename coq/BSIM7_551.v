(* BSIM7_551.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 551) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31503886247 ops=34643785 p=12 *)
Lemma bsim_551_00 : halts (TM_from_str "1RB1RD_0RC1RF_1LC0LA_1LE0RD_0LC1LA_0RG0RE_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34643801). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=163708345796 ops=34769507 p=12 *)
Lemma bsim_551_01 : halts (TM_from_str "1RB1LE_1LC1RE_1RA1LD_1RE1LF_1RB0RD_0LA0LG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34769523). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83867012758 ops=34784354 p=12 *)
Lemma bsim_551_02 : halts (TM_from_str "1RB1LF_1LC1RB_1LA1LD_1LC1RE_0RD0LD_0LG1LE_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34784370). vm_cast_no_check (eq_refl (Some true)). Qed.
