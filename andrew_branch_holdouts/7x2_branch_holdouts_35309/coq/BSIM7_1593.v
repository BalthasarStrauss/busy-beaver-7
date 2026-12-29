(* BSIM7_1593.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1593) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1352999602182 ops=3213055 p=12 *)
Lemma bsim_1593_00 : halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LE---_1LB0LF_0LG1LF_1LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3213071). vm_cast_no_check (eq_refl (Some true)). Qed.
