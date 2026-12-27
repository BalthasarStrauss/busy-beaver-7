(* BSIM7_10697.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10697) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61671996281392 ops=44838004 p=12 *)
Lemma bsim_10697_00 : halts (TM_from_str "1RB1LF_1RC0RG_1RD1RC_1LE0RB_1RG0LA_0LE0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44838020). vm_cast_no_check (eq_refl (Some true)). Qed.
