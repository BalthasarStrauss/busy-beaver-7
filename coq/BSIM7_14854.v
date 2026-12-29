(* BSIM7_14854.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14854) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19827429031192 ops=21759456 p=12 *)
Lemma bsim_14854_00 : halts (TM_from_str "1RB---_0RC1RG_1LD0RG_1LE1RE_1LF0RF_1LA0LG_1LC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21759472). vm_cast_no_check (eq_refl (Some true)). Qed.
