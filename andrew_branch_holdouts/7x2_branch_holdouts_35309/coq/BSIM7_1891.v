(* BSIM7_1891.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1891) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2859452037679 ops=7267364 p=12 *)
Lemma bsim_1891_00 : halts (TM_from_str "1RB0LF_1LC1RG_0RD0LC_0LB1RE_1LA0RB_1RD---_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7267380). vm_cast_no_check (eq_refl (Some true)). Qed.
