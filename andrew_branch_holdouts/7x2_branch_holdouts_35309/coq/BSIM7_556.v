(* BSIM7_556.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 556) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62136206938 ops=1114447 p=12 *)
Lemma bsim_556_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LF_1LF0LE_1RF1LG_0LA0RA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1114463). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46602638718 ops=1114447 p=12 *)
Lemma bsim_556_01 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_1LE1LG_1LF0LD_0LA0RA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1114463). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46602183636 ops=1114447 p=12 *)
Lemma bsim_556_02 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_1LE1LG_1LF0LD_0LA1LF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1114463). vm_cast_no_check (eq_refl (Some true)). Qed.
