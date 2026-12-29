(* BSIM7_14745.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14745) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66896511020580 ops=20002320 p=12 *)
Lemma bsim_14745_00 : halts (TM_from_str "1RB1LG_1LC0RB_1RF1LD_0LE---_1LF0RA_1LA0LE_0LF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20002336). vm_cast_no_check (eq_refl (Some true)). Qed.
