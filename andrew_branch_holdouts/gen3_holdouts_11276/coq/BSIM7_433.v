(* BSIM7_433.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 433) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1969923257898 ops=6293457 p=12 *)
Lemma bsim_433_00 : halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA0RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6293473). vm_cast_no_check (eq_refl (Some true)). Qed.
