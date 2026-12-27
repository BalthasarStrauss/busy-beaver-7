(* BSIM7_8894.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8894) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4657652055898 ops=40962911 p=12 *)
Lemma bsim_8894_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LC1LE_0RA0LE_1RG1LC_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40962927). vm_cast_no_check (eq_refl (Some true)). Qed.
