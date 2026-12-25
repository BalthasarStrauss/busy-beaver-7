(* BSIM7_216.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 216) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26290284413 ops=90353118 p=12 *)
Lemma bsim_216_00 : halts (TM_from_str "1RB0RE_1LC---_0LE0RD_1RF1LE_0LD1LC_0RF1RG_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 90353134). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1099357910395456 ops=96322457 p=12 *)
Lemma bsim_216_01 : halts (TM_from_str "1RB0LG_1RC1RA_0RD0RB_0RE0RG_1LE1RF_---1RA_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 96322473). vm_cast_no_check (eq_refl (Some true)). Qed.
