(* BSIM7_14372.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14372) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78313378915 ops=24929771 p=12 *)
Lemma bsim_14372_00 : halts (TM_from_str "1RB1RF_0LC---_1LF1RD_0RE0LG_1RC1LE_0RA0LE_1RF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24929787). vm_cast_no_check (eq_refl (Some true)). Qed.
