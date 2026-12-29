(* BSIM7_11576.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11576) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2339927491215 ops=32065392 p=6 *)
Lemma bsim_11576_00 : halts (TM_from_str "1RB0LD_1LC0RB_0RF1LD_1RE0LG_1RF1LE_1LC0RA_---0LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32065408). vm_cast_no_check (eq_refl (Some true)). Qed.
