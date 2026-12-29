(* BSIM7_3448.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3448) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62152678125326 ops=30682374 p=12 *)
Lemma bsim_3448_00 : halts (TM_from_str "1RB0LA_1RC1RE_0LD0LE_1RG1LA_---0RF_1RD1RA_1LA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30682390). vm_cast_no_check (eq_refl (Some true)). Qed.
