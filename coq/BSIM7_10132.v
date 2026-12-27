(* BSIM7_10132.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10132) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63065224887 ops=31033379 p=12 *)
Lemma bsim_10132_00 : halts (TM_from_str "1RB0RF_1LB1RC_0RE1LD_1LC1LE_0LD1RA_1RG1RC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31033395). vm_cast_no_check (eq_refl (Some true)). Qed.
