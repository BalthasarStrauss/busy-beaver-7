(* BSIM7_775.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 775) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184684492279 ops=1526277 p=12 *)
Lemma bsim_775_00 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RF_1RD1LA_1LB1RA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904597729 ops=1526277 p=12 *)
Lemma bsim_775_01 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RF_1RD1LA_1RE1RA_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904597731 ops=1526277 p=12 *)
Lemma bsim_775_02 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RF_1RD1LA_1RE1RA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.
