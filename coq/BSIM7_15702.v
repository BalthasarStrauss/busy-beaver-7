(* BSIM7_15702.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15702) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33320142910684 ops=27139717 p=12 *)
Lemma bsim_15702_00 : halts (TM_from_str "1RB1LD_1LC0RC_0LE0LD_1RA1RF_0RD1LG_0LG0RA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27139733). vm_cast_no_check (eq_refl (Some true)). Qed.
