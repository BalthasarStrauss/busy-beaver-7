(* BSIM7_2451.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2451) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21895233607 ops=16327505 p=6 *)
Lemma bsim_2451_00 : halts (TM_from_str "1RB0RE_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB0RG_1LE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 16327521). vm_cast_no_check (eq_refl (Some true)). Qed.
