(* BSIM7_13991.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13991) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48783382757 ops=23227628 p=12 *)
Lemma bsim_13991_00 : halts (TM_from_str "1RB1RE_1LC0RC_0LF1RD_---1LA_0RG1LF_1RA0LG_1LC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
