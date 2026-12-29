(* BSIM7_019.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 19) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=325395083769 ops=2010512 p=8 *)
Lemma bsim_019_00 : halts (TM_from_str "1RB0RF_1LC1LB_1RD0LC_1LE1LF_1RA0RB_---1RG_1RA0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 2010528). vm_cast_no_check (eq_refl (Some true)). Qed.
