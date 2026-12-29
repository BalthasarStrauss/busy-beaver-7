(* BSIM7_1834.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1834) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1795857371709 ops=6115974 p=12 *)
Lemma bsim_1834_00 : halts (TM_from_str "1RB---_0RC0RB_1LD1RB_1LE0LB_0LF1LC_1RB0LG_0LF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6115990). vm_cast_no_check (eq_refl (Some true)). Qed.
