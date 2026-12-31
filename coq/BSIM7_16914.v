(* BSIM7_16914.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16914) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34636926068301 ops=21393032 p=12 *)
Lemma bsim_16914_00 : halts (TM_from_str "1RB1LA_1LC0RA_1RE0LD_1RC0LF_0LA1RB_---1LG_1LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21393048). vm_cast_no_check (eq_refl (Some true)). Qed.
