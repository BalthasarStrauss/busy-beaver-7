(* BSIM7_13559.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13559) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22658942126 ops=29369386 p=10 *)
Lemma bsim_13559_00 : halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LF0RE_1LC0RF_1RG0LB_0RA1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29369402). vm_cast_no_check (eq_refl (Some true)). Qed.
