(* BSIM7_11022.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11022) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41346129262718 ops=21749168 p=12 *)
Lemma bsim_11022_00 : halts (TM_from_str "1RB0LD_1RC1RF_1LD1RG_0RA1LE_0LD0LB_0RD0LE_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21749184). vm_cast_no_check (eq_refl (Some true)). Qed.
