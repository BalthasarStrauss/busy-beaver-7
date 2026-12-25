(* BSIM7_416.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 416) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31015327715030 ops=24114180 p=12 *)
Lemma bsim_416_00 : halts (TM_from_str "1RB1LE_1RC0RF_0RD---_1RE0RA_1LA0LE_0RG1LA_0LB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24114196). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=45753610419415 ops=24950583 p=12 *)
Lemma bsim_416_01 : halts (TM_from_str "1RB0RE_1RC1RF_1LD1LC_1RA0LC_1LB1RB_0RG1LA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24950599). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33891133746993 ops=25216847 p=12 *)
Lemma bsim_416_02 : halts (TM_from_str "1RB---_1LB0RC_0RE1RD_1LE0LG_0LF1RF_1RA0LG_1LD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25216863). vm_cast_no_check (eq_refl (Some true)). Qed.
