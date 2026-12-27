(* BSIM7_8931.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8931) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=244702366683 ops=41094432 p=12 *)
Lemma bsim_8931_00 : halts (TM_from_str "1RB0RE_0LC1LA_1RF1LD_0RE0LF_---1LB_1RG0RC_1LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41094448). vm_cast_no_check (eq_refl (Some true)). Qed.
