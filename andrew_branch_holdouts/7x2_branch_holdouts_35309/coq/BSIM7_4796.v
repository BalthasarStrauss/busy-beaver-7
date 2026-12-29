(* BSIM7_4796.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4796) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31541763389 ops=1476804 p=12 *)
Lemma bsim_4796_00 : halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_0RB0RE_0RB0RF_0RG0LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1476820). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31541763389 ops=1476804 p=12 *)
Lemma bsim_4796_01 : halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_0RB0RE_0RB0RF_0RG0RG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1476820). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31541763389 ops=1476804 p=12 *)
Lemma bsim_4796_02 : halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_0RB0RE_0RB0RF_0RG1LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1476820). vm_cast_no_check (eq_refl (Some true)). Qed.
