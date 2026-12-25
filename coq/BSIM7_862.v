(* BSIM7_862.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 862) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=217755250862460 ops=21121833 p=12 *)
Lemma bsim_862_00 : halts (TM_from_str "1RB1LC_1LA0RE_0LD1LG_0LB0RF_1RB0LC_1RE1LC_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21121849). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=41974138020368 ops=21124041 p=9 *)
Lemma bsim_862_01 : halts (TM_from_str "1RB1RD_1RC0LE_0LA0RA_1RE0RG_1LF1LB_1RB1LD_---0LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21124057). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39931911619 ops=21212258 p=12 *)
Lemma bsim_862_02 : halts (TM_from_str "1RB1RB_0RC0RD_0LD1RF_1LE1LC_0RA1LD_1RG1LG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21212274). vm_cast_no_check (eq_refl (Some true)). Qed.
