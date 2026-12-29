(* BSIM7_090.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 90) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25085016789 ops=397192 p=12 *)
Lemma bsim_090_00 : halts (TM_from_str "1RB0LE_0RC0RA_0RD0RB_1LE0RF_1LF---_1LG0LC_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 397208). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=25085016789 ops=397192 p=12 *)
Lemma bsim_090_01 : halts (TM_from_str "1RB0LE_0RC0RA_0RD0RB_1LE1LA_1LF---_1LG0LC_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 397208). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=25085016785 ops=397192 p=12 *)
Lemma bsim_090_02 : halts (TM_from_str "1RB0LE_0RC0RA_0RD0RB_1LE1LF_1LF---_1LG0LC_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 397208). vm_cast_no_check (eq_refl (Some true)). Qed.
