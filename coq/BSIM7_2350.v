(* BSIM7_2350.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2350) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22346308036376 ops=32743847 p=12 *)
Lemma bsim_2350_00 : halts (TM_from_str "1RB0LC_1LC1RF_1LD1RC_1LA0LE_0RB1LD_1RG1RF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32743863). vm_cast_no_check (eq_refl (Some true)). Qed.
