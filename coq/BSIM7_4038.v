(* BSIM7_4038.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4038) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64970882404 ops=23152502 p=9 *)
Lemma bsim_4038_00 : halts (TM_from_str "1RB1LG_0RC1RE_1LD1RF_1LE1RG_1RA0LE_---1RC_1RD0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23152518). vm_cast_no_check (eq_refl (Some true)). Qed.
