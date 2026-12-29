(* BSIM7_14215.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14215) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96215464441 ops=24627659 p=12 *)
Lemma bsim_14215_00 : halts (TM_from_str "1RB0LB_1LC0RG_0LA1RD_---1RE_0LF0RC_1LF1LA_0RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24627675). vm_cast_no_check (eq_refl (Some true)). Qed.
