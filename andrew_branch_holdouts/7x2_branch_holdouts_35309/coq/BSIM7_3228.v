(* BSIM7_3228.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3228) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44468995846053 ops=28661169 p=12 *)
Lemma bsim_3228_00 : halts (TM_from_str "1RB1LD_0LC0RB_0RA1RD_0LE0LF_1LA0RF_1LC1LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28661185). vm_cast_no_check (eq_refl (Some true)). Qed.
