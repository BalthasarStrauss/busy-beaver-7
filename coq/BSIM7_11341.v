(* BSIM7_11341.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11341) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29069658139 ops=46932993 p=6 *)
Lemma bsim_11341_00 : halts (TM_from_str "1RB1RC_1LC0LD_0RF0LD_1LE0RG_0LC1LD_1RD---_1LD0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 46933009). vm_cast_no_check (eq_refl (Some true)). Qed.
