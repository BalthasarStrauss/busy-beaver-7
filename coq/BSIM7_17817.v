(* BSIM7_17817.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17817) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27131082417181 ops=23298338 p=12 *)
Lemma bsim_17817_00 : halts (TM_from_str "1RB---_0RC0RG_1LD0RF_0LD1LE_0LA0RG_1RG1RA_1RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23298354). vm_cast_no_check (eq_refl (Some true)). Qed.
