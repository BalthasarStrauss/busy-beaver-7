(* BSIM7_059.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 59) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=395780796436611 ops=55695293 p=12 *)
Lemma bsim_059_00 : halts (TM_from_str "1RB1LF_1LC1RE_1RA1LD_1RB0LD_1LA0RC_---1RG_1RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55695309). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=150199715212198 ops=55746675 p=12 *)
Lemma bsim_059_01 : halts (TM_from_str "1RB---_1LC1RG_1LE0LD_1LC0RD_0LF0LD_1RA0LA_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55746691). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=143800600212 ops=55979772 p=12 *)
Lemma bsim_059_02 : halts (TM_from_str "1RB1LA_0LA1RC_1RB1LD_1RF0RE_1LC0LE_1RG1RF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55979788). vm_cast_no_check (eq_refl (Some true)). Qed.
