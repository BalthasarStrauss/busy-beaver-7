(* BSIM7_13567.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13567) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29176099270 ops=21105713 p=12 *)
Lemma bsim_13567_00 : halts (TM_from_str "1RB1LD_1RC0RG_1LD1RB_---0LE_1RF1LE_1LG0RB_0LB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21105729). vm_cast_no_check (eq_refl (Some true)). Qed.
