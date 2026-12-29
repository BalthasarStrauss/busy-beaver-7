(* BSIM7_12005.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12005) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28508258397297 ops=29197632 p=10 *)
Lemma bsim_12005_00 : halts (TM_from_str "1RB1RG_0RC1RA_1RD1RB_1LE1LD_1RF0LD_---1RB_0RB0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29197648). vm_cast_no_check (eq_refl (Some true)). Qed.
