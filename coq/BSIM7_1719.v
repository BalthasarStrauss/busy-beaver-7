(* BSIM7_1719.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1719) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56957637368 ops=25465185 p=12 *)
Lemma bsim_1719_00 : halts (TM_from_str "1RB0RE_0LC1RA_1LD1LB_1RB1LF_1RC1LB_1LG0RB_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25465201). vm_cast_no_check (eq_refl (Some true)). Qed.
