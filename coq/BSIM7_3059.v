(* BSIM7_3059.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3059) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69991091537999 ops=36587110 p=12 *)
Lemma bsim_3059_00 : halts (TM_from_str "1RB0LC_1RC1RF_0LD0LG_1LE1LD_0RB0LF_1RB1LA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36587126). vm_cast_no_check (eq_refl (Some true)). Qed.
