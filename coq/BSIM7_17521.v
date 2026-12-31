(* BSIM7_17521.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17521) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85324335633437 ops=24721975 p=10 *)
Lemma bsim_17521_00 : halts (TM_from_str "1RB0LA_0RC0RD_1LA1LG_0RE1RA_1LF0RC_1LC---_0LE1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24721991). vm_cast_no_check (eq_refl (Some true)). Qed.
