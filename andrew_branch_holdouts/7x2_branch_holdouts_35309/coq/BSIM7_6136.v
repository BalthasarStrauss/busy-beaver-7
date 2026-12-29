(* BSIM7_6136.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6136) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060032542 ops=89974450 p=8 *)
Lemma bsim_6136_00 : halts (TM_from_str "1RB0RC_1RC1LA_1RD1RC_1LE1RB_---0LF_0RD0LG_1RD1LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 89974466). vm_cast_no_check (eq_refl (Some true)). Qed.
