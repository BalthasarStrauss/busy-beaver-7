(* BSIM7_3314.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3314) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=222906589166622 ops=35761346 p=12 *)
Lemma bsim_3314_00 : halts (TM_from_str "1RB0RF_1RC1RG_1RD0RE_1LE---_0LC1LF_1RB0LE_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35761362). vm_cast_no_check (eq_refl (Some true)). Qed.
