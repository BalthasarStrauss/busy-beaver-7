(* BSIM7_978.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 978) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37861173965 ops=30184845 p=3 *)
Lemma bsim_978_00 : halts (TM_from_str "1RB---_0LB1RC_1RD0LF_1LE0LG_0LA1LF_1LC1LD_1RC0RA") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 30184861). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42063174029 ops=30184845 p=3 *)
Lemma bsim_978_01 : halts (TM_from_str "1RB---_1RC0LE_1LD0LF_0LA1LE_1LB1LC_1RG0RF_0LG1RB") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 30184861). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58773899769158 ops=30254028 p=12 *)
Lemma bsim_978_02 : halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1LA0RE_0LF1RF_1RG---_0RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254044). vm_cast_no_check (eq_refl (Some true)). Qed.
