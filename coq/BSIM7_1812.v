(* BSIM7_1812.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1812) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19254268404 ops=26475937 p=4 *)
Lemma bsim_1812_00 : halts (TM_from_str "1RB0LG_0LC1RC_0LF1LD_0LE0RB_1LB1RE_1LA1RG_0RE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 26475953). vm_cast_no_check (eq_refl (Some true)). Qed.
