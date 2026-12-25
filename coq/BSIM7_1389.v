(* BSIM7_1389.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1389) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101986779635468 ops=23228703 p=8 *)
Lemma bsim_1389_00 : halts (TM_from_str "1RB0LB_1RC1LF_0RD1RA_1LE0RE_0LA0RG_0RC0LF_1RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23228719). vm_cast_no_check (eq_refl (Some true)). Qed.
