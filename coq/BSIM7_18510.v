(* BSIM7_18510.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18510) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65270837563 ops=23305989 p=12 *)
Lemma bsim_18510_00 : halts (TM_from_str "1RB0LD_0LC1LB_0RD1LA_0RE1RC_0LA0RF_1RG1LF_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23306005). vm_cast_no_check (eq_refl (Some true)). Qed.
