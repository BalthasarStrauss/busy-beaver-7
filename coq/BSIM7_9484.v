(* BSIM7_9484.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9484) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156163550254373 ops=42570279 p=12 *)
Lemma bsim_9484_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LE0RD_1LF1LB_1LD1RB_1RB0LG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42570295). vm_cast_no_check (eq_refl (Some true)). Qed.
