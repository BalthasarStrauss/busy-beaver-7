(* BSIM7_4194.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4194) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83724201133 ops=48018839 p=12 *)
Lemma bsim_4194_00 : halts (TM_from_str "1RB1LF_0LC1RB_---1RD_1LE1RF_1LA1LD_0LG0RD_1LB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018855). vm_cast_no_check (eq_refl (Some true)). Qed.
