(* BSIM7_2885.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2885) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145194922580 ops=36006594 p=12 *)
Lemma bsim_2885_00 : halts (TM_from_str "1RB0LD_0RC1RA_0RD1LF_1LE1RC_1LA0LC_---0LG_1LD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36006610). vm_cast_no_check (eq_refl (Some true)). Qed.
