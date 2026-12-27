(* BSIM7_7235.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7235) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14773501104068 ops=22761096 p=4 *)
Lemma bsim_7235_00 : halts (TM_from_str "1RB1RC_1LC1RF_0RG1LD_0LE0LB_0RF1LC_0RD---_1RA1LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 22761112). vm_cast_no_check (eq_refl (Some true)). Qed.
