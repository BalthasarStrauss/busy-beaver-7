(* BSIM7_3435.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3435) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62152655595820 ops=30682374 p=12 *)
Lemma bsim_3435_00 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RF_1RD1LA_1RE1RA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30682390). vm_cast_no_check (eq_refl (Some true)). Qed.
