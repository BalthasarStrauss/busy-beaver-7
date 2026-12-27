(* BSIM7_10009.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10009) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101571985733970 ops=43740786 p=12 *)
Lemma bsim_10009_00 : halts (TM_from_str "1RB1RE_1LC0RG_0LA0LD_1RC1LF_1RA0LB_0LD0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.
