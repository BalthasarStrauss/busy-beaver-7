(* BSIM7_3089.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3089) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=278185571779481 ops=36970991 p=12 *)
Lemma bsim_3089_00 : halts (TM_from_str "1RB---_0RC1RC_1LD0RB_1RE0LG_0RA1RF_1RC1RE_0LD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36971007). vm_cast_no_check (eq_refl (Some true)). Qed.
