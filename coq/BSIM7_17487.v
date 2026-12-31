(* BSIM7_17487.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17487) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38026398513214 ops=23476390 p=12 *)
Lemma bsim_17487_00 : halts (TM_from_str "1RB0LE_0RC0RF_1LD---_1RA0RG_0LD1LE_1RD1LA_0LF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23476406). vm_cast_no_check (eq_refl (Some true)). Qed.
