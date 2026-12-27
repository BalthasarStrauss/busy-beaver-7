(* BSIM7_6631.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6631) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=151601779971 ops=37493128 p=12 *)
Lemma bsim_6631_00 : halts (TM_from_str "1RB1LB_1LA0LC_1LF1RD_0RE0RF_1RC0RB_1LE1RG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37493144). vm_cast_no_check (eq_refl (Some true)). Qed.
