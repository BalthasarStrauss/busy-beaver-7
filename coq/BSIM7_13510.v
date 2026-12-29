(* BSIM7_13510.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13510) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16088606621566 ops=23633766 p=12 *)
Lemma bsim_13510_00 : halts (TM_from_str "1RB0LE_1RC1RB_1LD0RB_---1LA_1LF0LG_1LA0LE_1LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23633782). vm_cast_no_check (eq_refl (Some true)). Qed.
