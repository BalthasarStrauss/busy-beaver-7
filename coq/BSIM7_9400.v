(* BSIM7_9400.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9400) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=233296662417275 ops=42237420 p=12 *)
Lemma bsim_9400_00 : halts (TM_from_str "1RB0RA_0LC1RG_1RF1RD_1LE---_0RF0LE_0LB1LE_0RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42237436). vm_cast_no_check (eq_refl (Some true)). Qed.
