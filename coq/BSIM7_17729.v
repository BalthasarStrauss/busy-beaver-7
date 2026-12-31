(* BSIM7_17729.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17729) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10386921450011 ops=22810708 p=12 *)
Lemma bsim_17729_00 : halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_1RE0LB_0LB---_1LA1LG_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22810724). vm_cast_no_check (eq_refl (Some true)). Qed.
