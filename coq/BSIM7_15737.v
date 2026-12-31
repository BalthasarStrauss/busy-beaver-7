(* BSIM7_15737.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15737) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10054749112129 ops=27276647 p=8 *)
Lemma bsim_15737_00 : halts (TM_from_str "1RB---_1LC0LB_0RE0LD_1LB0RD_0RF1RE_1RG1RC_0LC0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27276663). vm_cast_no_check (eq_refl (Some true)). Qed.
