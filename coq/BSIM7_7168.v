(* BSIM7_7168.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7168) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147279488722546 ops=30293332 p=12 *)
Lemma bsim_7168_00 : halts (TM_from_str "1RB0RA_1LC1LF_1LD0LB_1LE---_1RB1LG_0RF1RA_0LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30293348). vm_cast_no_check (eq_refl (Some true)). Qed.
