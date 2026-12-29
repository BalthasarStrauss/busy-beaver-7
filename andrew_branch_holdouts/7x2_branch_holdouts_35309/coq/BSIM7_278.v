(* BSIM7_278.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=3008544034 ops=545908 p=12 *)
Lemma bsim_278_00 : ~ halts (TM_from_str "1RB0LD_0RC1LC_1RD0RE_1LA1RF_1LA1RA_0LA1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 545924). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=3007459118 ops=545908 p=12 *)
Lemma bsim_278_01 : ~ halts (TM_from_str "1RB0LD_0RC1LC_1RD0RE_1LA1RF_1RA1RA_0LA1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 545924). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=57912983881 ops=546174 p=12 *)
Lemma bsim_278_02 : halts (TM_from_str "1RB0LC_0RC0LG_1LD0RF_1LE0LB_0LA0LB_0RC0RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 546190). vm_cast_no_check (eq_refl (Some true)). Qed.
