(* BSIM7_11458.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11458) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62833364342422 ops=47442830 p=8 *)
Lemma bsim_11458_00 : halts (TM_from_str "1RB1LC_1RC1LA_1LD0LG_1LE0RD_0LF0LA_1LG---_0LA1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 47442846). vm_cast_no_check (eq_refl (Some true)). Qed.
