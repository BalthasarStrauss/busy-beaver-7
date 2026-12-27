(* BSIM7_6965.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6965) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46780512918419 ops=24498305 p=10 *)
Lemma bsim_6965_00 : halts (TM_from_str "1RB1RC_1RC1LE_1LD0RA_---0RB_0LF1LC_0LG1LB_0RG1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24498321). vm_cast_no_check (eq_refl (Some true)). Qed.
