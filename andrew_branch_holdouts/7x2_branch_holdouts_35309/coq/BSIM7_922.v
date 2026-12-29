(* BSIM7_922.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 922) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27969004724 ops=1567380 p=12 *)
Lemma bsim_922_00 : halts (TM_from_str "1RB0LG_0RC1RF_0RD0RF_1LE1RD_1LF---_0RA1RB_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27969004724 ops=1567380 p=12 *)
Lemma bsim_922_01 : halts (TM_from_str "1RB0LG_0RC1RF_1RD0RF_1LE0RD_---1LF_0RA1RB_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27969004723 ops=1567380 p=12 *)
Lemma bsim_922_02 : halts (TM_from_str "1RB0LG_0RC1RF_1RD0RF_1LE0RE_---1LF_0RA1RB_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.
