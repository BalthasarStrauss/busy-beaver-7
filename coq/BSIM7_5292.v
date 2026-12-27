(* BSIM7_5292.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5292) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134329629505096 ops=33289677 p=12 *)
Lemma bsim_5292_00 : halts (TM_from_str "1RB---_1RC1RE_1RD0RG_1LE0RA_0RF0LE_1LD1LB_0RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33289693). vm_cast_no_check (eq_refl (Some true)). Qed.
