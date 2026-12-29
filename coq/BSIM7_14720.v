(* BSIM7_14720.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14720) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15077140131262 ops=25700080 p=4 *)
Lemma bsim_14720_00 : halts (TM_from_str "1RB1RA_0RC1LF_1RD1RG_1RE0LD_0LB---_1RG0LF_1LD0RA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 25700096). vm_cast_no_check (eq_refl (Some true)). Qed.
