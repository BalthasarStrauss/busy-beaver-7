(* BSIM7_14876.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14876) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=212137250397652 ops=23790527 p=8 *)
Lemma bsim_14876_00 : halts (TM_from_str "1RB0RF_1LC0RA_1RA0LD_0LC1LE_1LF0LG_0LC0RD_---1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23790543). vm_cast_no_check (eq_refl (Some true)). Qed.
