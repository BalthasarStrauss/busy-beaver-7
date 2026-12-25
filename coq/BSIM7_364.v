(* BSIM7_364.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 364) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=255246069233 ops=44608475 p=12 *)
Lemma bsim_364_00 : halts (TM_from_str "1RB0RE_1RC0LG_1RD0RF_0LA1LB_1LF---_1LD0RD_1LB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44608491). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=320020092607846 ops=51141687 p=12 *)
Lemma bsim_364_01 : halts (TM_from_str "1RB---_0LC0LG_1RC1LD_1LE0RF_1LB0LA_1RB0RD_1LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51141703). vm_cast_no_check (eq_refl (Some true)). Qed.
