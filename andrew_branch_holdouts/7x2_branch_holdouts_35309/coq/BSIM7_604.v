(* BSIM7_604.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 604) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45353656932 ops=1449708 p=6 *)
Lemma bsim_604_00 : halts (TM_from_str "1RB0RE_0RC0LB_1LD1RC_1LB0RE_0RF1RF_1RA0LG_---0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 1449724). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=86731459026 ops=1451779 p=12 *)
Lemma bsim_604_01 : halts (TM_from_str "1RB---_1LC0RB_0LF1LD_1LE0LE_1LB0LC_1RA0LG_1LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1451795). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=86729199338 ops=1451779 p=12 *)
Lemma bsim_604_02 : halts (TM_from_str "1RB---_1LC0RB_0LF1LD_1LE0LE_1LB0LC_1RA0LG_1LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1451795). vm_cast_no_check (eq_refl (Some true)). Qed.
