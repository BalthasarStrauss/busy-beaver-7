(* BSIM7_16667.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16667) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31622681355161 ops=22767821 p=12 *)
Lemma bsim_16667_00 : halts (TM_from_str "1RB0RD_1LC---_0RC0LD_1RE1LC_1RF1RG_1RA0LC_1RD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22767837). vm_cast_no_check (eq_refl (Some true)). Qed.
