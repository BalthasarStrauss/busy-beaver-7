(* BSIM7_13978.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13978) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9232809068147 ops=22810708 p=12 *)
Lemma bsim_13978_00 : halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1RA0LB_1LA1LF_1RG0RA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22810724). vm_cast_no_check (eq_refl (Some true)). Qed.
