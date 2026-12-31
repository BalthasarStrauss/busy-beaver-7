(* BSIM7_18327.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18327) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9232809068147 ops=22810708 p=12 *)
Lemma bsim_18327_00 : halts (TM_from_str "1RB---_1LC1RE_1LF0LD_1RE0LB_1RB0RG_1LE1LG_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22810724). vm_cast_no_check (eq_refl (Some true)). Qed.
