(* BSIM7_9158.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9158) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39638086962518 ops=31530489 p=12 *)
Lemma bsim_9158_00 : halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_0RF1RE_1LG0LC_0LD1RA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31530505). vm_cast_no_check (eq_refl (Some true)). Qed.
