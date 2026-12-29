(* BSIM7_3459.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3459) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62152678125328 ops=30682374 p=12 *)
Lemma bsim_3459_00 : halts (TM_from_str "1RB0LA_1RC0RG_0LD0LE_1RE1LA_1LA0RF_1RD1RA_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30682390). vm_cast_no_check (eq_refl (Some true)). Qed.
