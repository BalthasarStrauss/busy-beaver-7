(* BSIM7_555.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 555) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62136206922 ops=1114447 p=12 *)
Lemma bsim_555_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LF_1LF0LE_1LD0LG_0LA0RA_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1114463). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62136206920 ops=1114447 p=12 *)
Lemma bsim_555_01 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LF_1LF0LE_1LD1LG_0LA0RA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1114463). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62136206940 ops=1114447 p=12 *)
Lemma bsim_555_02 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LF_1LF0LE_1RF0LG_0LA0RA_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1114463). vm_cast_no_check (eq_refl (Some true)). Qed.
