(* BSIM7_1059.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1059) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148644423015 ops=2166841 p=12 *)
Lemma bsim_1059_00 : halts (TM_from_str "1RB---_1LC1RA_0LD0LB_1LE0RB_1RF1LC_1RG0RF_0LE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2166857). vm_cast_no_check (eq_refl (Some true)). Qed.
