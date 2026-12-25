(* BSIM7_1010.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1010) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=476638682809481 ops=36783390 p=12 *)
Lemma bsim_1010_00 : halts (TM_from_str "1RB1RF_1RC---_1LD0RE_0LG1LE_0RG0LA_0LD1LF_1RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36783406). vm_cast_no_check (eq_refl (Some true)). Qed.
