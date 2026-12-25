(* BSIM7_259.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 259) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=273053820445 ops=20256158 p=8 *)
Lemma bsim_259_00 : halts (TM_from_str "1RB0LE_1RC1LD_1LB1RE_0LA0RB_1RF0LB_1RG---_0RA0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20256174). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65422587031 ops=27076751 p=12 *)
Lemma bsim_259_01 : halts (TM_from_str "1RB0RD_1LC1RA_0RA1RD_0LE1LD_1LF1LA_0RG0RC_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27076767). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=231560205914 ops=54326568 p=12 *)
Lemma bsim_259_02 : halts (TM_from_str "1RB1RE_1LC1LG_1RD0LB_0RF1LE_1LD0RA_0RA0LC_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54326584). vm_cast_no_check (eq_refl (Some true)). Qed.
