(* BSIM7_13603.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13603) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56840894124 ops=22012047 p=12 *)
Lemma bsim_13603_00 : halts (TM_from_str "1RB1RD_1LC1RG_1LD0LB_0LE0RA_0LF0RB_1RG---_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22012063). vm_cast_no_check (eq_refl (Some true)). Qed.
