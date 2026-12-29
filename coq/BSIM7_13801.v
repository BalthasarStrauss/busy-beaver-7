(* BSIM7_13801.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13801) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26055806659375 ops=22012881 p=12 *)
Lemma bsim_13801_00 : halts (TM_from_str "1RB---_0LC1LG_1LD1RC_1RE1LB_0RF0RE_1LB1LD_0LD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22012897). vm_cast_no_check (eq_refl (Some true)). Qed.
