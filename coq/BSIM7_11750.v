(* BSIM7_11750.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11750) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27488047638549 ops=27389320 p=12 *)
Lemma bsim_11750_00 : halts (TM_from_str "1RB1RA_0LC1RD_0LD1LC_0LE0RF_1RF0LE_0RA0RG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27389336). vm_cast_no_check (eq_refl (Some true)). Qed.
