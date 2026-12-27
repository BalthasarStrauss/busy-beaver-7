(* BSIM7_10655.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10655) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64968604574264 ops=35914551 p=8 *)
Lemma bsim_10655_00 : halts (TM_from_str "1RB0RC_1LC1RA_1LD0LC_1RE---_0RA0LF_0LG1LG_1RG0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35914567). vm_cast_no_check (eq_refl (Some true)). Qed.
