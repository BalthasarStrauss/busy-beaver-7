(* BSIM7_14520.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14520) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71750618513 ops=23686620 p=12 *)
Lemma bsim_14520_00 : halts (TM_from_str "1RB1RF_0RC0LF_1LD1RA_0LE---_1RB1LE_0RG1LG_1LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23686636). vm_cast_no_check (eq_refl (Some true)). Qed.
