(* BSIM7_13309.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13309) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16126079306825 ops=21852367 p=12 *)
Lemma bsim_13309_00 : halts (TM_from_str "1RB1LD_1LC---_1RF0LD_1LE1LA_0LC0LE_0RG1RC_1LG0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21852383). vm_cast_no_check (eq_refl (Some true)). Qed.
