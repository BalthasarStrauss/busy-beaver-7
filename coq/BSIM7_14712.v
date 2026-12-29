(* BSIM7_14712.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14712) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70144647366 ops=25633862 p=12 *)
Lemma bsim_14712_00 : halts (TM_from_str "1RB0RF_1RC1RG_0LD1LA_---1LE_1RC1LE_0RD0LG_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
