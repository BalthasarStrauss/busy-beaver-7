(* BSIM7_565.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10899205471 ops=1147838 p=4 *)
Lemma bsim_565_00 : halts (TM_from_str "1RB1RA_0RC0LA_1RD---_1RE0RE_1LF0RD_1LG0LF_0LB0LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 1147854). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50746089273 ops=1148074 p=12 *)
Lemma bsim_565_01 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB0RB_1LE0LA_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1148090). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62095651903 ops=1159518 p=12 *)
Lemma bsim_565_02 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0LE_0LA1LD_---0RA_1LD1LG_0LC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1159534). vm_cast_no_check (eq_refl (Some true)). Qed.
