(* BSIM7_970.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 970) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=192504064214 ops=1891894 p=12 *)
Lemma bsim_970_00 : halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RE1LF_0RB0RE_1RC0LG_0LF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1891910). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=475184855230 ops=1904105 p=12 *)
Lemma bsim_970_01 : halts (TM_from_str "1RB1RD_1RC---_0LA0RC_1LE1LC_1LG0LF_0LD1LF_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1904121). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28178988572 ops=1909068 p=12 *)
Lemma bsim_970_02 : halts (TM_from_str "1RB1LG_0LC0RA_1RD1LB_1LE---_0LD0LF_1LA0LA_0RB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1909084). vm_cast_no_check (eq_refl (Some true)). Qed.
