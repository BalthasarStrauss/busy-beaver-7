(* BSIM7_17397.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17397) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26474813797 ops=21916630 p=10 *)
Lemma bsim_17397_00 : halts (TM_from_str "1RB0RB_1RC0LF_1LD1LE_---0LE_1LD1RA_1RG1LF_1RA0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21916646). vm_cast_no_check (eq_refl (Some true)). Qed.
