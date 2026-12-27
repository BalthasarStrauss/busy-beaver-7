(* BSIM7_3022.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3022) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76158336578924 ops=32875011 p=8 *)
Lemma bsim_3022_00 : halts (TM_from_str "1RB0RA_1LC1RG_1RD1LD_0LE1RA_0LC1LF_1LB1LC_---1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32875027). vm_cast_no_check (eq_refl (Some true)). Qed.
