(* BSIM7_13197.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13197) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40495406422 ops=30618132 p=11 *)
Lemma bsim_13197_00 : halts (TM_from_str "1RB---_1RC1RB_1LD0LD_1LE0LE_1RF0LD_1RG0RA_0RF0RD") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 30618148). vm_cast_no_check (eq_refl (Some true)). Qed.
