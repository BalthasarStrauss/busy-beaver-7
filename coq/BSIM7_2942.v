(* BSIM7_2942.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2942) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=172156343259257 ops=23042101 p=12 *)
Lemma bsim_2942_00 : halts (TM_from_str "1RB1RA_0RC1RD_0LD1RC_1LE0RG_---0LF_1LG1RF_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23042117). vm_cast_no_check (eq_refl (Some true)). Qed.
