(* BSIM7_18843.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18843) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85582511704 ops=25126362 p=9 *)
Lemma bsim_18843_00 : halts (TM_from_str "1RB---_1RC0RE_0LD0RC_0RA1LE_1LG0LF_0LE0LB_0LC1LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 25126378). vm_cast_no_check (eq_refl (Some true)). Qed.
