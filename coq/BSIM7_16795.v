(* BSIM7_16795.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16795) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37680264391 ops=22042289 p=12 *)
Lemma bsim_16795_00 : halts (TM_from_str "1RB0RD_0LC1RB_1RG1LD_1RE1RA_0LG1LF_0RB1LC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22042305). vm_cast_no_check (eq_refl (Some true)). Qed.
