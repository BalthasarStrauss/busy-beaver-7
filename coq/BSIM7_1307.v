(* BSIM7_1307.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1307) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1573525705526 ops=21898927 p=12 *)
Lemma bsim_1307_00 : halts (TM_from_str "1RB1RA_1LC1RE_1RA1LD_1LC0LC_0RF0RD_---1RG_0RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21898943). vm_cast_no_check (eq_refl (Some true)). Qed.
