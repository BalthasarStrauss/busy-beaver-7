(* BSIM7_10951.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10951) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13516359908377 ops=46261990 p=8 *)
Lemma bsim_10951_00 : halts (TM_from_str "1RB0RD_1LC0RF_0LD1LD_0LE1LG_1RF1LC_0RA---_0LE0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46262006). vm_cast_no_check (eq_refl (Some true)). Qed.
