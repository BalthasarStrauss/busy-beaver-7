(* BSIM7_242.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 242) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=367707102814477 ops=88655509 p=12 *)
Lemma bsim_242_00 : halts (TM_from_str "1RB1RG_1RC1RA_0LD1LC_1RG0LE_0RF0LF_1LB---_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 88655525). vm_cast_no_check (eq_refl (Some true)). Qed.
