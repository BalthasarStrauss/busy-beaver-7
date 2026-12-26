(* BSIM7_1640.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29165825396 ops=21942747 p=12 *)
Lemma bsim_1640_00 : halts (TM_from_str "1RB0LE_0RC1RC_1RD1RG_1LA0LB_1LD1LF_1LB1LF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21942763). vm_cast_no_check (eq_refl (Some true)). Qed.
