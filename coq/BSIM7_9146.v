(* BSIM7_9146.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88889859684892 ops=30307786 p=10 *)
Lemma bsim_9146_00 : halts (TM_from_str "1RB---_1RC0LB_0RD1RE_0LE1RF_1LB0RC_0RE1RG_0RF1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30307802). vm_cast_no_check (eq_refl (Some true)). Qed.
