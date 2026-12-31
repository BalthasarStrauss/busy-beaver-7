(* BSIM7_16785.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16785) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45207125627241 ops=20769865 p=10 *)
Lemma bsim_16785_00 : halts (TM_from_str "1RB---_0LC1RD_1RF0RD_1RE0LC_1RF0RC_1LG1RA_1LC0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20769881). vm_cast_no_check (eq_refl (Some true)). Qed.
