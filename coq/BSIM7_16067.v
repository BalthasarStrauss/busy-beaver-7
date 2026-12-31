(* BSIM7_16067.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16067) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43980620300277 ops=22325886 p=12 *)
Lemma bsim_16067_00 : halts (TM_from_str "1RB1LB_0LC0RG_1LF0LD_1LE---_0RA1LC_1LA0RF_1LF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22325902). vm_cast_no_check (eq_refl (Some true)). Qed.
