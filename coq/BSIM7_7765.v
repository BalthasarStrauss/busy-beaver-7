(* BSIM7_7765.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7765) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65171190577 ops=30090715 p=12 *)
Lemma bsim_7765_00 : halts (TM_from_str "1RB0LG_1LC1LA_1RD1LC_---1RE_0RF0RB_0LB0RG_1RC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30090731). vm_cast_no_check (eq_refl (Some true)). Qed.
