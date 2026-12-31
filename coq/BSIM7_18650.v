(* BSIM7_18650.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18650) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136428001640774 ops=24192346 p=12 *)
Lemma bsim_18650_00 : halts (TM_from_str "1RB0RG_0LC0RC_1RD0RD_1RE0LF_1LD0RA_1LB0LD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24192362). vm_cast_no_check (eq_refl (Some true)). Qed.
