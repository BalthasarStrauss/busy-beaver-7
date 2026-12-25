(* BSIM7_234.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 234) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56083231090023 ops=25650947 p=7 *)
Lemma bsim_234_00 : halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LA1RC_1LG1LF_1RG0LB_1LD0LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25650963). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=176068261524213 ops=43743506 p=10 *)
Lemma bsim_234_01 : halts (TM_from_str "1RB---_0RC0LA_1LD0RD_1RE0LG_1RG1LF_0LD0LF_0RB1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 43743522). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=607790074442737 ops=79852886 p=10 *)
Lemma bsim_234_02 : halts (TM_from_str "1RB0LE_1RC0RA_1LD0RB_1RE0LC_1LG0LF_---1RE_0LA0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 79852902). vm_cast_no_check (eq_refl (Some true)). Qed.
