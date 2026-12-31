(* BSIM7_18799.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18799) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66046905492160 ops=24888305 p=7 *)
Lemma bsim_18799_00 : halts (TM_from_str "1RB0RB_1LC0RA_0LD1LC_1RA0LE_1LF1LE_0LC0LG_---0RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24888321). vm_cast_no_check (eq_refl (Some true)). Qed.
