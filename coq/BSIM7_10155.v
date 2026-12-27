(* BSIM7_10155.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10155) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737622574200 ops=34087062 p=12 *)
Lemma bsim_10155_00 : halts (TM_from_str "1RB0RE_1RC0RA_1LD0RB_1LE0LC_0LF1LG_1RB0RA_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34087078). vm_cast_no_check (eq_refl (Some true)). Qed.
