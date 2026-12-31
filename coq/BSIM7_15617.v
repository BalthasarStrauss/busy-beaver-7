(* BSIM7_15617.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15617) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68718920824 ops=26823617 p=12 *)
Lemma bsim_15617_00 : halts (TM_from_str "1RB1LC_1LA1RB_0RD0RE_1LF1LB_1LE1RC_1LG1RA_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26823633). vm_cast_no_check (eq_refl (Some true)). Qed.
