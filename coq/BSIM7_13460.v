(* BSIM7_13460.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13460) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105334037182 ops=42019804 p=12 *)
Lemma bsim_13460_00 : halts (TM_from_str "1RB0RB_1RC1LE_1RD0RF_1LB0RF_0LB0LC_1RA1RG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42019820). vm_cast_no_check (eq_refl (Some true)). Qed.
