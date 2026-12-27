(* BSIM7_7888.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7888) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25538668708047 ops=33194281 p=12 *)
Lemma bsim_7888_00 : halts (TM_from_str "1RB1RG_1LC0RF_---1LD_1LE1LD_1RF0LB_1RA1LF_1RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33194297). vm_cast_no_check (eq_refl (Some true)). Qed.
