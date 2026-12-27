(* BSIM7_7818.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76909167221751 ops=31616928 p=10 *)
Lemma bsim_7818_00 : halts (TM_from_str "1RB0LB_0RC0RB_1LD1LA_1LE---_0LF0RA_0LG1LC_1RA0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31616944). vm_cast_no_check (eq_refl (Some true)). Qed.
