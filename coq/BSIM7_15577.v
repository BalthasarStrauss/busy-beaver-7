(* BSIM7_15577.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15577) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28038808559892 ops=24863312 p=12 *)
Lemma bsim_15577_00 : halts (TM_from_str "1RB0RA_0LC0RD_1RD1LB_1RB1LE_1LF---_1LD1LG_0RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24863328). vm_cast_no_check (eq_refl (Some true)). Qed.
