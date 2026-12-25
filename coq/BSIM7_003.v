(* BSIM7_003.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70368895188267 ops=20692226 p=8 *)
Lemma bsim_003_00 : halts (TM_from_str "1RB0RG_0RC---_0RD1LC_1LE1RA_1LF0LF_1RC0LE_1RC0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20692242). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=127245800951633 ops=20760785 p=12 *)
Lemma bsim_003_01 : halts (TM_from_str "1RB0LA_1RC---_0LD1LD_1RE1RD_0RF1RG_0LG1RF_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760801). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=63871891339 ops=20964823 p=12 *)
Lemma bsim_003_02 : halts (TM_from_str "1RB1LA_1LC1RF_1LD1RD_1RG0RE_1LE0LA_1LE0RC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20964839). vm_cast_no_check (eq_refl (Some true)). Qed.
