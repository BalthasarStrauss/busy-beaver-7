(* BSIM7_1836.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1836) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1795857371719 ops=6115974 p=12 *)
Lemma bsim_1836_00 : halts (TM_from_str "1RB0LF_0RC0RB_1LD1RB_1LE0LB_0LA1LC_0LA1LG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6115990). vm_cast_no_check (eq_refl (Some true)). Qed.
