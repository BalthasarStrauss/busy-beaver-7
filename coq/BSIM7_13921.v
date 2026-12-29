(* BSIM7_13921.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13921) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668928007 ops=23029722 p=12 *)
Lemma bsim_13921_00 : halts (TM_from_str "1RB1LG_1RC1RE_1LD0RB_1LD1LE_1RF1LE_---1RG_0RD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029738). vm_cast_no_check (eq_refl (Some true)). Qed.
