(* BSIM7_5878.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5878) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2391937638275 ops=36790003 p=2 *)
Lemma bsim_5878_00 : halts (TM_from_str "1RB0RG_1LC0LF_1LF0LD_0RE0RF_0LB0RG_1RD0LC_1RA---") c0.
Proof. apply (accel_halts _ 2 (N.to_nat 200000) 36790019). vm_cast_no_check (eq_refl (Some true)). Qed.
