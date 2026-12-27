(* BSIM7_7294.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7294) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2963900689067 ops=30649708 p=11 *)
Lemma bsim_7294_00 : halts (TM_from_str "1RB1LD_1RC0LB_1LD1RE_1RE0LD_0RF1RA_1RA0RG_1RF---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 30649724). vm_cast_no_check (eq_refl (Some true)). Qed.
