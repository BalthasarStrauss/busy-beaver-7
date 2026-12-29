(* BSIM7_2773.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2773) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1869397768 ops=23029977 p=11 *)
Lemma bsim_2773_00 : ~ halts (TM_from_str "1RB---_1LC0RD_1RD0LC_0RE1RA_0LB1RF_1RG1LE_0LB0RF") c0.
Proof. apply (accel_nonhalts _ 11 (N.to_nat 200000) 23029993). vm_cast_no_check (eq_refl (Some false)). Qed.
