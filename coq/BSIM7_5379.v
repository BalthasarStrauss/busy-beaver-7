(* BSIM7_5379.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5379) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140669129669397 ops=23174282 p=10 *)
Lemma bsim_5379_00 : halts (TM_from_str "1RB1LG_0RC0LA_0RD1RD_1LE1RC_1RC0LF_---1LA_0LC1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23174298). vm_cast_no_check (eq_refl (Some true)). Qed.
