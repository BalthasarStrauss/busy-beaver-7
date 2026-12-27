(* BSIM7_9197.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9197) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=132079083505237 ops=37839037 p=12 *)
Lemma bsim_9197_00 : halts (TM_from_str "1RB0RF_1LC0RA_1LD0LB_1LE1RG_0RA0LB_1LC1RA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37839053). vm_cast_no_check (eq_refl (Some true)). Qed.
