(* BSIM7_17300.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17300) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59135682553 ops=24300392 p=12 *)
Lemma bsim_17300_00 : halts (TM_from_str "1RB1LC_1LC---_0LA0RD_0RE1RD_1RC1RF_1LG0LD_1LB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24300408). vm_cast_no_check (eq_refl (Some true)). Qed.
