(* BSIM7_943.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 943) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53707695868632 ops=31436729 p=4 *)
Lemma bsim_943_00 : halts (TM_from_str "1RB0LE_1RC0RG_0RD1LA_0LE---_1LA1LF_1LB0LF_0RA1RE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 31436745). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=111541599284184 ops=31709378 p=7 *)
Lemma bsim_943_01 : halts (TM_from_str "1RB1LC_0RC1RE_0LD1RG_0RE0RG_1RF---_1LA0RB_0LB0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31709394). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=57207721249860 ops=31960509 p=10 *)
Lemma bsim_943_02 : halts (TM_from_str "1RB1LE_1RC---_1LD0RD_0RF0LE_0LA0LD_1RG1RB_0RE0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31960525). vm_cast_no_check (eq_refl (Some true)). Qed.
