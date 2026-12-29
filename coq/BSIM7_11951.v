(* BSIM7_11951.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11951) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10386921450011 ops=22810708 p=12 *)
Lemma bsim_11951_00 : halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_1LE0LB_0RB---_1LA1LG_1LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22810724). vm_cast_no_check (eq_refl (Some true)). Qed.
