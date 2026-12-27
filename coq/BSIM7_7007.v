(* BSIM7_7007.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7007) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7006808373302 ops=30670416 p=7 *)
Lemma bsim_7007_00 : halts (TM_from_str "1RB---_1LC0LG_1LE0RD_0RF1RC_1RF0LB_1RA0LF_1RC0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30670432). vm_cast_no_check (eq_refl (Some true)). Qed.
