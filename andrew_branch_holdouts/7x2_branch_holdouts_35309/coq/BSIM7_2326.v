(* BSIM7_2326.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2326) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19205932760 ops=13953382 p=12 *)
Lemma bsim_2326_00 : halts (TM_from_str "1RB1RG_1LC---_1RF1LD_1LE1LD_1LC1LG_1LG0RC_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 13953398). vm_cast_no_check (eq_refl (Some true)). Qed.
