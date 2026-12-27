(* BSIM7_5343.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5343) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24836729848535 ops=20439234 p=12 *)
Lemma bsim_5343_00 : halts (TM_from_str "1RB1LC_1RC1RB_1LD0RB_0LA1LE_0LG0LF_1LD1RD_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20439250). vm_cast_no_check (eq_refl (Some true)). Qed.
