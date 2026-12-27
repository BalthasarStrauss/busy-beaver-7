(* BSIM7_8850.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8850) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=132267471513393 ops=40801480 p=12 *)
Lemma bsim_8850_00 : halts (TM_from_str "1RB1LE_1RC1LE_1RD---_1LA0RG_1LF0RA_0LB0LF_1RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40801496). vm_cast_no_check (eq_refl (Some true)). Qed.
