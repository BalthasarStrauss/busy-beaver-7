(* BSIM7_4174.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117634878259455 ops=22307463 p=12 *)
Lemma bsim_4174_00 : halts (TM_from_str "1RB---_1RC1LF_0RD0RB_0LE1LA_1LB0RG_1RF0LG_1RE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22307479). vm_cast_no_check (eq_refl (Some true)). Qed.
