(* BSIM7_6303.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6303) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10768246550605 ops=26617708 p=8 *)
Lemma bsim_6303_00 : halts (TM_from_str "1RB0RG_1RC1RF_0LD0LE_0LE1LD_1RA0LD_0RE1RB_---0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26617724). vm_cast_no_check (eq_refl (Some true)). Qed.
