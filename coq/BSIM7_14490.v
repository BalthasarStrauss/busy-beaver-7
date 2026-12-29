(* BSIM7_14490.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14490) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38821322770357 ops=20138879 p=12 *)
Lemma bsim_14490_00 : halts (TM_from_str "1RB0RD_1RC0RG_1LD0LA_1RA0LE_1LD1RF_0LD---_0RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20138895). vm_cast_no_check (eq_refl (Some true)). Qed.
