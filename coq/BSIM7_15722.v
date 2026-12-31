(* BSIM7_15722.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15722) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31267279215668 ops=27223306 p=12 *)
Lemma bsim_15722_00 : halts (TM_from_str "1RB0RA_0LC0RA_---1LD_1LE1LB_0LF0LD_1LG0RD_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27223322). vm_cast_no_check (eq_refl (Some true)). Qed.
