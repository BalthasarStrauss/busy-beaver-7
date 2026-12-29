(* BSIM7_12347.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12347) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74414093580 ops=32307387 p=12 *)
Lemma bsim_12347_00 : halts (TM_from_str "1RB0RC_1LC1LB_0LA0LD_1RE1LD_0RC1RF_1RG0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32307403). vm_cast_no_check (eq_refl (Some true)). Qed.
