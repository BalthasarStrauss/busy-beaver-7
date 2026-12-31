(* BSIM7_16954.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16954) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117944037996 ops=23429338 p=12 *)
Lemma bsim_16954_00 : halts (TM_from_str "1RB0RE_1LC0RA_1RF0LD_1LA1RD_---0LB_1RG1RC_0LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23429354). vm_cast_no_check (eq_refl (Some true)). Qed.
