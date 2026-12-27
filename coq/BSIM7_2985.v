(* BSIM7_2985.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2985) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37171771036127 ops=27605806 p=12 *)
Lemma bsim_2985_00 : halts (TM_from_str "1RB1RE_1RC1RB_1RD0RG_0RE---_1LF0RA_1LG1LF_0RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27605822). vm_cast_no_check (eq_refl (Some true)). Qed.
