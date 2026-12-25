(* BSIM7_666.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 666) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=284262385770078 ops=33328632 p=12 *)
Lemma bsim_666_00 : halts (TM_from_str "1RB1LA_0RC1RF_0LD---_1LE1LA_0RF0LE_1RD0RG_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33328648). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=168805775168920 ops=33401576 p=12 *)
Lemma bsim_666_01 : halts (TM_from_str "1RB1LG_1LC---_1LD1LC_1RE0LF_1RC0RE_0LA1LD_0RC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33401592). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=44467830309 ops=33528148 p=12 *)
Lemma bsim_666_02 : halts (TM_from_str "1RB0LE_1LC1RA_0RE0RD_0LF0LE_1LD1RC_1RA1LG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33528164). vm_cast_no_check (eq_refl (Some true)). Qed.
