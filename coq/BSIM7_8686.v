(* BSIM7_8686.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8686) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84799041095 ops=40360561 p=12 *)
Lemma bsim_8686_00 : halts (TM_from_str "1RB0LG_0RC0LA_1LD1RF_0LE0LB_1LB0RC_0RC1RC_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40360577). vm_cast_no_check (eq_refl (Some true)). Qed.
