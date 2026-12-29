(* BSIM7_13380.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13380) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75848550893 ops=30036483 p=12 *)
Lemma bsim_13380_00 : halts (TM_from_str "1RB1LE_0RC0RC_1RD---_0LE1RF_1LA1LD_1RD0RG_1RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30036499). vm_cast_no_check (eq_refl (Some true)). Qed.
