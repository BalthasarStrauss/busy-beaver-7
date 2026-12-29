(* BSIM7_872.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 872) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100040849342281 ops=35560392 p=12 *)
Lemma bsim_872_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35560408). vm_cast_no_check (eq_refl (Some true)). Qed.
