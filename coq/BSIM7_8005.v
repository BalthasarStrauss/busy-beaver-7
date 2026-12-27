(* BSIM7_8005.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8005) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86533849820 ops=22479068 p=12 *)
Lemma bsim_8005_00 : halts (TM_from_str "1RB0RE_1LC0RB_1RF1LD_1RD1LE_1RG0LC_0RA0LC_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22479084). vm_cast_no_check (eq_refl (Some true)). Qed.
