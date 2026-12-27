(* BSIM7_6342.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6342) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1542230094244 ops=33254558 p=8 *)
Lemma bsim_6342_00 : halts (TM_from_str "1RB---_1RC0RE_1RD0RE_1LE1LD_1RF0LD_1RG0RB_0RA1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 33254574). vm_cast_no_check (eq_refl (Some true)). Qed.
