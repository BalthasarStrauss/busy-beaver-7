(* BSIM7_9476.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9476) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60180801013456 ops=42565897 p=12 *)
Lemma bsim_9476_00 : halts (TM_from_str "1RB---_1LC0RD_1RF0RB_0LE1RD_1RC1RA_1LG0LF_0RE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42565913). vm_cast_no_check (eq_refl (Some true)). Qed.
