(* BSIM7_12103.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12103) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11108227284409 ops=23123180 p=12 *)
Lemma bsim_12103_00 : halts (TM_from_str "1RB1LF_0LC0RB_1RD1LC_1RB1RE_1RB0LA_1LG0LA_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23123196). vm_cast_no_check (eq_refl (Some true)). Qed.
