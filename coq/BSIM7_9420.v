(* BSIM7_9420.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9420) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=209213408615147 ops=42318708 p=12 *)
Lemma bsim_9420_00 : halts (TM_from_str "1RB1LG_0RC0RE_0LD1RA_1LB1RF_0LD0RF_1LD0RA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42318724). vm_cast_no_check (eq_refl (Some true)). Qed.
