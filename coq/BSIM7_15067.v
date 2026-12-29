(* BSIM7_15067.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15067) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123281816613 ops=25286028 p=10 *)
Lemma bsim_15067_00 : halts (TM_from_str "1RB0LF_1LC1LB_1RD1LA_1LF0RE_1RC1LC_1RF0LG_---1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25286044). vm_cast_no_check (eq_refl (Some true)). Qed.
