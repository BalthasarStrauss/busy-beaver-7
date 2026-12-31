(* BSIM7_17360.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17360) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55647288029 ops=24319410 p=12 *)
Lemma bsim_17360_00 : halts (TM_from_str "1RB1RD_0RC1LF_1LD1RC_1LE1LB_1RB0LA_0LG0LE_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24319426). vm_cast_no_check (eq_refl (Some true)). Qed.
