(* BSIM7_1394.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1394) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8102037113256 ops=23245280 p=12 *)
Lemma bsim_1394_00 : halts (TM_from_str "1RB1RA_1RC0LC_1LD1RG_---1LE_1LF0LF_1LB1RC_0RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23245296). vm_cast_no_check (eq_refl (Some true)). Qed.
