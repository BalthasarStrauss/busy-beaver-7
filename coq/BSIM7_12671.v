(* BSIM7_12671.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12671) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115028237593186 ops=27198448 p=10 *)
Lemma bsim_12671_00 : halts (TM_from_str "1RB0LA_1LC1RE_1LB1RD_0RB0LC_1RF1LA_1RB0RG_---0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27198464). vm_cast_no_check (eq_refl (Some true)). Qed.
