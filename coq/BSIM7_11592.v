(* BSIM7_11592.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11592) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082628438329 ops=34905146 p=12 *)
Lemma bsim_11592_00 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_0LA1RD_0LC1LG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34905162). vm_cast_no_check (eq_refl (Some true)). Qed.
