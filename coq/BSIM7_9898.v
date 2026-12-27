(* BSIM7_9898.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9898) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107393673682 ops=43274946 p=12 *)
Lemma bsim_9898_00 : halts (TM_from_str "1RB0LF_1LC0RG_1RF1LD_1RE0RC_---0RC_1LA1LF_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43274962). vm_cast_no_check (eq_refl (Some true)). Qed.
