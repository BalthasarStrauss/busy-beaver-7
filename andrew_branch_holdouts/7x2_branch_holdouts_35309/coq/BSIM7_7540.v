(* BSIM7_7540.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7540) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10069888715612461 ops=385773978 p=12 *)
Lemma bsim_7540_00 : halts (TM_from_str "1RB0LC_0RC1RG_1RD0LA_1LE1RF_1LF0LE_0RC0RA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 385773994). vm_cast_no_check (eq_refl (Some true)). Qed.
