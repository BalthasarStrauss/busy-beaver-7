(* BSIM7_12841.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12841) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=159754972489008 ops=29254021 p=9 *)
Lemma bsim_12841_00 : halts (TM_from_str "1RB0RF_0LB0RC_0RD---_1LE0LD_1RA0LD_1RG0LB_1LD1RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 29254037). vm_cast_no_check (eq_refl (Some true)). Qed.
