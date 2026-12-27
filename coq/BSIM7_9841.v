(* BSIM7_9841.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9841) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78980389088 ops=43103821 p=10 *)
Lemma bsim_9841_00 : halts (TM_from_str "1RB1LF_1LC0RE_1LA0LD_0RB1RC_0RF1RE_0LG1LD_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 43103837). vm_cast_no_check (eq_refl (Some true)). Qed.
