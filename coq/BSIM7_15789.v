(* BSIM7_15789.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15789) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60958931661 ops=23227628 p=12 *)
Lemma bsim_15789_00 : halts (TM_from_str "1RB0LC_1LC0RE_1LE1RD_0RC1LA_0LF0RG_1RA0LB_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
