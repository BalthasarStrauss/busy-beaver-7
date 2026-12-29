(* BSIM7_12480.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12480) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54667589150 ops=26609911 p=6 *)
Lemma bsim_12480_00 : halts (TM_from_str "1RB---_1LC0RC_1RE0LD_0LB0LF_0RB1RB_1LE1LG_0LG1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26609927). vm_cast_no_check (eq_refl (Some true)). Qed.
