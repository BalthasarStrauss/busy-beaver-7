(* BSIM7_14713.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14713) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52640621008 ops=25633862 p=12 *)
Lemma bsim_14713_00 : halts (TM_from_str "1RB1RA_1RC1RF_0LD0LA_0RE1LD_---0LF_1RG1LE_0LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
