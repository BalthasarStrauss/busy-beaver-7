(* BSIM7_14519.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14519) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47285811286358 ops=23646501 p=12 *)
Lemma bsim_14519_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1LE0LG_1LF1RC_1RE0LD_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23646517). vm_cast_no_check (eq_refl (Some true)). Qed.
