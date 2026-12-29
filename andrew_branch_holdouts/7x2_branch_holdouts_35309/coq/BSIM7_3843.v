(* BSIM7_3843.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3843) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45608689348 ops=33706980 p=12 *)
Lemma bsim_3843_00 : halts (TM_from_str "1RB---_1LC1RE_1LD0LB_1RB1LF_0RB0RC_0LC0LG_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33706996). vm_cast_no_check (eq_refl (Some true)). Qed.
