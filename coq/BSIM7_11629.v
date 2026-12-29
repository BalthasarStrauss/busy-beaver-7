(* BSIM7_11629.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11629) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97443089709 ops=42156200 p=9 *)
Lemma bsim_11629_00 : halts (TM_from_str "1RB1RD_1RC1RF_1LD0RG_0RF1LE_1LF0LE_1LA0RA_---0RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 42156216). vm_cast_no_check (eq_refl (Some true)). Qed.
