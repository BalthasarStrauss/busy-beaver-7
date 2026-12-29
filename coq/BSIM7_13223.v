(* BSIM7_13223.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13223) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63417586834128 ops=34677558 p=12 *)
Lemma bsim_13223_00 : halts (TM_from_str "1RB1LB_1LC---_0LD0LB_1LE0RB_1RF0RA_0LG0RF_0RE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34677574). vm_cast_no_check (eq_refl (Some true)). Qed.
