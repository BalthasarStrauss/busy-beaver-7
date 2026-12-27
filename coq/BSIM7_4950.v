(* BSIM7_4950.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4950) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72762116911188 ops=30857887 p=7 *)
Lemma bsim_4950_00 : halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_1LB---_1RB0RE_0LG1LC_0LE1RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30857903). vm_cast_no_check (eq_refl (Some true)). Qed.
