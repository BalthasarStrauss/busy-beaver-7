(* BSIM7_12897.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12897) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72258800761832 ops=36636867 p=12 *)
Lemma bsim_12897_00 : halts (TM_from_str "1RB1RC_0LC1RA_1LG1RD_1LE0LE_1LF1RF_0RA0LG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36636883). vm_cast_no_check (eq_refl (Some true)). Qed.
