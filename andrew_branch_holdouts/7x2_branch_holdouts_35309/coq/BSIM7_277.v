(* BSIM7_277.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 277) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11994277026 ops=542125 p=12 *)
Lemma bsim_277_00 : halts (TM_from_str "1RB0RD_1RC0LB_1LD1RE_1RA1LB_0LF0RC_---1LG_1LG1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 542141). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=3007459130 ops=545908 p=12 *)
Lemma bsim_277_01 : ~ halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA1LA_0LA1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 545924). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=3007459118 ops=545908 p=12 *)
Lemma bsim_277_02 : ~ halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA1RA_0LA1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 545924). vm_cast_no_check (eq_refl (Some false)). Qed.
