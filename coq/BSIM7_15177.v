(* BSIM7_15177.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15177) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54971350476366 ops=26220751 p=12 *)
Lemma bsim_15177_00 : halts (TM_from_str "1RB0LF_1RC1RA_0RD1LD_1RE0RB_1RF1RG_1LA0LF_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26220767). vm_cast_no_check (eq_refl (Some true)). Qed.
