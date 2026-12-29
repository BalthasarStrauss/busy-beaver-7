(* BSIM7_252.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 252) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=3006529770 ops=507168 p=12 *)
Lemma bsim_252_00 : ~ halts (TM_from_str "1RB---_0LC1LD_1RE0LD_1LC1RB_0RF0LF_1RD0RG_1RC0RA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 507184). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=21856913526 ops=512802 p=4 *)
Lemma bsim_252_01 : halts (TM_from_str "1RB0LG_1RC0LE_1RD0RF_1LE1RF_1RB1LB_1RA0LG_---1LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 512818). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=24308737574 ops=512944 p=4 *)
Lemma bsim_252_02 : halts (TM_from_str "1RB1LB_1RC0LA_1RD0RE_1LA1RG_0RF---_0LG0LD_1RA0RA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 512960). vm_cast_no_check (eq_refl (Some true)). Qed.
