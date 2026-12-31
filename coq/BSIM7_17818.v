(* BSIM7_17818.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88483866686 ops=23429338 p=12 *)
Lemma bsim_17818_00 : halts (TM_from_str "1RB1RE_1LC0RA_1RF0LD_1LA0RG_---1LF_1RG1RC_0LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23429354). vm_cast_no_check (eq_refl (Some true)). Qed.
