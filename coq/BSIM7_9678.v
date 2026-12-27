(* BSIM7_9678.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9678) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20475008757445 ops=32301030 p=12 *)
Lemma bsim_9678_00 : halts (TM_from_str "1RB---_1RC1RF_1RD0RA_1LE0RB_0LG0LF_1LB0LD_1RB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32301046). vm_cast_no_check (eq_refl (Some true)). Qed.
