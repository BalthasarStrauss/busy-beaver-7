(* BSIM7_14032.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14032) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66615627926470 ops=20221547 p=12 *)
Lemma bsim_14032_00 : halts (TM_from_str "1RB1RG_1RC0RA_0RD0RC_1LE1RF_1LD---_1LA0LF_0LG1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20221563). vm_cast_no_check (eq_refl (Some true)). Qed.
