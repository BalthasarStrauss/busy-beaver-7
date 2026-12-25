(* BSIM7_553.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 553) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107527228037 ops=36083944 p=12 *)
Lemma bsim_553_00 : halts (TM_from_str "1RB1LG_0RC0RA_1RD---_1RE1LD_1LF1RG_1LA1RD_0LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36083960). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=78875977706 ops=36085943 p=12 *)
Lemma bsim_553_01 : halts (TM_from_str "1RB1RG_1RC0RF_1LD0RB_1LE1LD_1LB1LG_---1RG_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36085959). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=75185707516 ops=36482836 p=12 *)
Lemma bsim_553_02 : halts (TM_from_str "1RB0LB_1LA1RC_0RD1RB_1RG1LE_1LD0RF_1RB1RE_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36482852). vm_cast_no_check (eq_refl (Some true)). Qed.
