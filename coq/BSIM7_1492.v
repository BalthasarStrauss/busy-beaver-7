(* BSIM7_1492.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1492) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107225966432242 ops=24205101 p=8 *)
Lemma bsim_1492_00 : halts (TM_from_str "1RB0RE_1RC1LE_1LD1RA_0RB0LB_1RF0LD_1RG0RB_0RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24205117). vm_cast_no_check (eq_refl (Some true)). Qed.
