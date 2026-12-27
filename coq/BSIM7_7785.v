(* BSIM7_7785.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7785) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58596930829291 ops=30504308 p=10 *)
Lemma bsim_7785_00 : halts (TM_from_str "1RB0LG_1LC0RD_1LA0LB_1LF1RE_0RF1LF_0LA0RD_1LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30504324). vm_cast_no_check (eq_refl (Some true)). Qed.
