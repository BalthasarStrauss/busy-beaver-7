(* BSIM7_6237.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6237) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112698839601 ops=37928830 p=12 *)
Lemma bsim_6237_00 : halts (TM_from_str "1RB1RE_1RC0RD_1LD1RF_1LF1LE_0LD0LB_0RG1RA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37928846). vm_cast_no_check (eq_refl (Some true)). Qed.
