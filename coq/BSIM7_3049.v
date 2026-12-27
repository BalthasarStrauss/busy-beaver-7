(* BSIM7_3049.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3049) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=171576341992786 ops=35214330 p=8 *)
Lemma bsim_3049_00 : halts (TM_from_str "1RB0RE_1LC1LD_1RD0RC_1LE1LG_0LC0LF_1LA---_1LB1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35214346). vm_cast_no_check (eq_refl (Some true)). Qed.
