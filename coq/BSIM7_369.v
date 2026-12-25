(* BSIM7_369.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 369) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49263021566 ops=20974449 p=12 *)
Lemma bsim_369_00 : halts (TM_from_str "1RB1RC_0LC1RG_0RA1LD_1RE0LA_1LF1RD_---0LB_1LF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20974465). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92227858738792 ops=33122761 p=12 *)
Lemma bsim_369_01 : halts (TM_from_str "1RB1LE_0RC0RG_0LD1RA_1LD0LE_1RE0LF_1RC1RA_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33122777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=179145834966 ops=35882394 p=12 *)
Lemma bsim_369_02 : halts (TM_from_str "1RB0LC_1LA1RA_0RD0LE_1LA1RF_1RD1LC_0RE0RG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35882410). vm_cast_no_check (eq_refl (Some true)). Qed.
