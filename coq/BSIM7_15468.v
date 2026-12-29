(* BSIM7_15468.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15468) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66231639452469 ops=21617119 p=12 *)
Lemma bsim_15468_00 : halts (TM_from_str "1RB1RG_1LC1RD_1LA0LC_0RE1RC_1RA0RF_1RG---_1RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21617135). vm_cast_no_check (eq_refl (Some true)). Qed.
