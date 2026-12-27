(* BSIM7_3019.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3019) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74803438109 ops=32449084 p=12 *)
Lemma bsim_3019_00 : halts (TM_from_str "1RB0LF_0RC0RD_1LA1RC_1LE1RD_0LB0LC_0LG0LB_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32449100). vm_cast_no_check (eq_refl (Some true)). Qed.
