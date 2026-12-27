(* BSIM7_2484.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2484) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47329049795009 ops=34258110 p=10 *)
Lemma bsim_2484_00 : halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1RB1LE_0LF1LG_0LD0LD_0LE0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34258126). vm_cast_no_check (eq_refl (Some true)). Qed.
