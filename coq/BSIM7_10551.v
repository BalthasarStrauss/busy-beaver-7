(* BSIM7_10551.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10551) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34595589962503 ops=21765311 p=8 *)
Lemma bsim_10551_00 : halts (TM_from_str "1RB0RG_1LC0LD_1RD0LC_1LE0RF_0RG1LC_1RA0RB_---1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21765327). vm_cast_no_check (eq_refl (Some true)). Qed.
