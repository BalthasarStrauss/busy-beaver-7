(* BSIM7_9432.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9432) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=676244988185 ops=42387708 p=6 *)
Lemma bsim_9432_00 : halts (TM_from_str "1RB0RD_1LC1RC_0LE0LD_1LC0RF_1RF0LD_1RA0RG_1RC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42387724). vm_cast_no_check (eq_refl (Some true)). Qed.
