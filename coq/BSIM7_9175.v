(* BSIM7_9175.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9175) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14625000784816 ops=33479576 p=3 *)
Lemma bsim_9175_00 : halts (TM_from_str "1RB0RF_0LC1RC_0LA1LD_0LE0LG_1LF0LB_0RG---_1LC1LA") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 33479592). vm_cast_no_check (eq_refl (Some true)). Qed.
