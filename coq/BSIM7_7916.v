(* BSIM7_7916.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7916) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=232821970778884 ops=33882788 p=12 *)
Lemma bsim_7916_00 : halts (TM_from_str "1RB1LC_1LA1RA_0LD0LF_0RE0LG_1RF0RD_0LB0RD_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33882804). vm_cast_no_check (eq_refl (Some true)). Qed.
