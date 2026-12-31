(* BSIM7_18595.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18595) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115091813586384 ops=23755769 p=12 *)
Lemma bsim_18595_00 : halts (TM_from_str "1RB1LE_1RC0RA_1RD0RD_1RE1RF_1LF1LA_0RG0LE_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23755785). vm_cast_no_check (eq_refl (Some true)). Qed.
