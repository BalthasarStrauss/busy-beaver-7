(* BSIM7_8378.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8378) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=404070647989266 ops=39379824 p=12 *)
Lemma bsim_8378_00 : halts (TM_from_str "1RB0LG_0RC0RA_1LD1LC_1LE0RD_1LF0LE_0LG1RC_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39379840). vm_cast_no_check (eq_refl (Some true)). Qed.
