(* BSIM7_7063.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7063) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=476638647157863 ops=36783390 p=12 *)
Lemma bsim_7063_00 : halts (TM_from_str "1RB1LE_1RC---_1LD0RE_0LF1LE_0RF0LA_1RB0LG_0LD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36783406). vm_cast_no_check (eq_refl (Some true)). Qed.
