(* BSIM7_8473.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8473) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=227204302552738 ops=40038593 p=12 *)
Lemma bsim_8473_00 : halts (TM_from_str "1RB0LF_1LC1LD_1LA0LD_1LC1LE_0RA0RG_1RG---_1RE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40038609). vm_cast_no_check (eq_refl (Some true)). Qed.
