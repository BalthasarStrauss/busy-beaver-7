(* BSIM7_17384.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17384) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95132674068326 ops=20564656 p=9 *)
Lemma bsim_17384_00 : halts (TM_from_str "1RB1LB_1LC0LG_1RF1LD_1LE0RD_0LB---_0LD1RC_0LA1RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20564672). vm_cast_no_check (eq_refl (Some true)). Qed.
