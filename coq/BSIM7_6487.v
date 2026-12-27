(* BSIM7_6487.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6487) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42607318222 ops=20964824 p=12 *)
Lemma bsim_6487_00 : halts (TM_from_str "1RB1LA_0RC0LE_1LD0LA_1LC---_1LF1RF_1RG0RC_0RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20964840). vm_cast_no_check (eq_refl (Some true)). Qed.
