(* BSIM7_17996.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17996) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70368777733788 ops=20189288 p=12 *)
Lemma bsim_17996_00 : halts (TM_from_str "1RB1RF_1LC0RB_1RE0LD_0LC1LD_0RE1RA_0LG0RG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20189304). vm_cast_no_check (eq_refl (Some true)). Qed.
