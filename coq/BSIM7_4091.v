(* BSIM7_4091.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4091) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52281528683881 ops=30617273 p=10 *)
Lemma bsim_4091_00 : halts (TM_from_str "1RB0LB_1RC1LB_1RD0LF_1RE0RG_1LA0RA_---1RE_1RF1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30617289). vm_cast_no_check (eq_refl (Some true)). Qed.
