(* BSIM7_17298.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17298) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136017700423 ops=24289406 p=12 *)
Lemma bsim_17298_00 : halts (TM_from_str "1RB1LG_0RC1RF_1LD1RB_1RE1RA_0LF1LE_1RB0LA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24289422). vm_cast_no_check (eq_refl (Some true)). Qed.
