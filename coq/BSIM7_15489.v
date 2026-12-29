(* BSIM7_15489.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15489) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9000151873392 ops=24793911 p=12 *)
Lemma bsim_15489_00 : halts (TM_from_str "1RB0LE_1RC1RA_1LD1RE_1RF0LC_1LD0RB_---1RG_1RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24793927). vm_cast_no_check (eq_refl (Some true)). Qed.
