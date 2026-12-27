(* BSIM7_8309.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8309) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23592017463570 ops=39065597 p=6 *)
Lemma bsim_8309_00 : halts (TM_from_str "1RB---_0LC0LF_1RD0RC_1RE1RC_1LB1RA_1LG1LB_1RC1LG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 39065613). vm_cast_no_check (eq_refl (Some true)). Qed.
