(* BSIM7_911.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760784801291 ops=20760785 p=12 *)
Lemma bsim_911_00 : halts (TM_from_str "1RB0LA_1RC---_0LC1RD_1RE1RD_0RF1RG_0LG1RF_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760801). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=305233552002 ops=20786869 p=9 *)
Lemma bsim_911_01 : halts (TM_from_str "1RB0LC_1LB1RC_0LG0LD_---1LE_1LF1RE_1LA0RF_0LE0RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20786885). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=228909137986 ops=20786869 p=9 *)
Lemma bsim_911_02 : halts (TM_from_str "1RB1RF_1RC1LF_1LD0RG_0RB0LE_1LA1LF_0RD0LD_0RF---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20786885). vm_cast_no_check (eq_refl (Some true)). Qed.
