(* BSIM7_047.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 47) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83746935131 ops=48032199 p=12 *)
Lemma bsim_047_00 : halts (TM_from_str "1RB0LE_1RC1LG_1RD1RB_1LA1RG_---1LF_1LB1LF_0RC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48032215). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=683497620807 ops=48079471 p=12 *)
Lemma bsim_047_01 : halts (TM_from_str "1RB0LA_1LC0RE_0LF0LD_1RA0LA_0RF---_0RG0LC_1RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48079487). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1025159757741 ops=48079471 p=12 *)
Lemma bsim_047_02 : halts (TM_from_str "1RB0LA_1LC0RE_1RF0LD_1RA0RF_0RC---_0LG0LA_0RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48079487). vm_cast_no_check (eq_refl (Some true)). Qed.
