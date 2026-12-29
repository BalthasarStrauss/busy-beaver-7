(* BSIM7_1690.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1690) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22253903174 ops=4062064 p=8 *)
Lemma bsim_1690_00 : halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LB0LB_0LF0RB_1LC---_0LA0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 4062080). vm_cast_no_check (eq_refl (Some true)). Qed.
