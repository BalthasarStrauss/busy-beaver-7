(* BSIM7_10133.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10133) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18439241489576 ops=31051690 p=12 *)
Lemma bsim_10133_00 : halts (TM_from_str "1RB1RG_0LC0RG_---1LD_1LE1LD_0LF1LB_1RG0RG_1RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31051706). vm_cast_no_check (eq_refl (Some true)). Qed.
