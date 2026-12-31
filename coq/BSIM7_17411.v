(* BSIM7_17411.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17411) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36590441615 ops=23227628 p=12 *)
Lemma bsim_17411_00 : halts (TM_from_str "1RB0RG_1LC1RA_0LE1RD_0RF1LE_1RA0LF_1LC1RD_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
