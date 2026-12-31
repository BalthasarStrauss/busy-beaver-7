(* BSIM7_17146.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19013457796574 ops=23476390 p=12 *)
Lemma bsim_17146_00 : halts (TM_from_str "1RB0LE_0RC1LF_1LD---_1RA0RF_0LD1LE_0LG1RF_1RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23476406). vm_cast_no_check (eq_refl (Some true)). Qed.
