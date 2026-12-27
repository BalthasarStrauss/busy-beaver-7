(* BSIM7_8656.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8656) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=227204302552738 ops=40038593 p=12 *)
Lemma bsim_8656_00 : halts (TM_from_str "1RB0LG_1LC1LD_1RF0LD_1LE1LF_1LA0LD_0RA0RC_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40038609). vm_cast_no_check (eq_refl (Some true)). Qed.
