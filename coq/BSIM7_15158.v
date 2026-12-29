(* BSIM7_15158.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15158) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41979026475458 ops=25290554 p=12 *)
Lemma bsim_15158_00 : halts (TM_from_str "1RB1RF_1RC1LG_1RD---_0RE0RD_1LF0LB_1LE0LA_1LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25290570). vm_cast_no_check (eq_refl (Some true)). Qed.
