(* BSIM7_18440.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18440) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48783380309 ops=23227628 p=12 *)
Lemma bsim_18440_00 : halts (TM_from_str "1RB1LE_1LC0RF_1LF1RD_0RC1LE_1RA0LC_0LE0RG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
